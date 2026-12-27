# Build

The development is written for Lean 4.36.0 and uses only the Lean core library: there
are no external dependencies and no Lake project. All modules are in `AF-NP/`.

## Requirements

- [elan](https://lean-lang.org/install/), the Lean toolchain manager, with Lean 4.36.0
  installed:

  ```
  elan toolchain install leanprover/lean4:v4.36.0
  ```

  The `lean-toolchain` file in the repository root makes elan select this version for
  every `lean` command run inside the repository. `lean --version`, run there, should
  report `Lean (version 4.36.0, ...)`.
- Python 3.10 or later, for the check script below. A build by hand needs only Lean.

## Full check

`AF-NP/check_lean.py` builds and checks the whole development. It uses only the Python
standard library, has no system-specific steps, and can be started from any directory:

```
python3 AF-NP/check_lean.py                     # compile and check axioms
python3 AF-NP/check_lean.py --replay            # also recheck in a fresh kernel
python3 AF-NP/check_lean.py --replay --kernels  # also run the six external checkers
```

On Windows, use `python` or `py` in place of `python3` if that is how Python is
installed. The script always calls `lean +leanprover/lean4:v4.36.0`, so it uses that
version wherever it is started.

- Without options, it compiles every module in `AF-NP/` in import order, from a fresh
  build directory, with warnings treated as errors. Most modules contain
  `#print axioms` commands; the script requires every reported axiom to be one of
  `propext`, `Classical.choice` and `Quot.sound`, and requires a report for each
  statement on its list, among them the main theorem
  `TreeTime.TapeBridge.unrestricted_np_complete` in `AF-NP/TapeTotal.lean`.
- `--replay` then loads all compiled modules together and rechecks every declaration
  with `leanchecker --fresh`.
- `--kernels` then exports the main theorem and the other listed statements, with all
  their dependencies, and checks the export with the six checkers in the toolchain's
  `bin` directory: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`,
  `con-leche` and `con-ron`. The script stops and names any of them that is missing.

The script prints one line per module and stops with a nonzero exit code at the first
failure. Among its output, a successful run with `--replay --kernels` prints these
three lines, in this order:

```
Passed 100 modules and 275 axiom reports.
Kernel replay passed.
All six checkers accepted the export.
```

Build files are written to a temporary directory under `AF-NP/.lean-build` and removed
when the script ends. On the machine used to test these instructions, the full run took
about three minutes.

## Compiling by hand

Each module is compiled by `lean` on its own (there is no lakefile, so `lake build`
does not apply):

1. Create an output directory for the compiled `.olean` files and set the environment
   variable `LEAN_PATH` to its absolute path, so that Lean finds compiled imports there:
   `export LEAN_PATH=/path/to/out` in a POSIX shell, `$env:LEAN_PATH = 'C:\path\to\out'`
   in PowerShell, `set LEAN_PATH=C:\path\to\out` in cmd.
2. In `AF-NP/`, compile each module with

   ```
   lean -o <out>/<Module>.olean <Module>.lean
   ```

   in an order in which every module comes after the modules named in its `import`
   lines. Six modules import nothing (`Boundary`, `Completion`, `Cover`, `Forcing`,
   `FourPositions`, `TreeMachine`); `Exports.lean`, which imports `TapeTotal`, `Vmpc`
   and `Forcing`, comes last.

While compiling, Lean prints one line per `#print axioms` command, either
`'Name' depends on axioms: [...]` or `'Name' does not depend on any axioms`; every
listed axiom should be `propext`, `Classical.choice` or `Quot.sound`. The report for
the main theorem is printed when `TapeTotal.lean` is compiled.

## Compiling all modules with PowerShell

The following commands, run in PowerShell from the repository root, perform the build
by hand above for all modules, writing the compiled files to `.lean-build`:

```powershell
elan toolchain install leanprover/lean4:v4.36.0

$ErrorActionPreference = 'Stop'
$root = (Get-Location).Path
$build = Join-Path $root '.lean-build'
New-Item -ItemType Directory -Force -Path $build | Out-Null
$env:LEAN_PATH = $build
$files = Get-ChildItem (Join-Path $root 'AF-NP') -Filter '*.lean'
$pending = @{}
foreach ($file in $files) {
    $deps = @(Get-Content -LiteralPath $file.FullName -Encoding utf8 |
        Where-Object { $_ -match '^import\s+' } |
        ForEach-Object { ($_ -replace '^import\s+', '').Trim() })
    $pending[$file.BaseName] = @{ file = $file; deps = $deps }
}
Set-Location (Join-Path $root 'AF-NP')
try {
    while ($pending.Count -gt 0) {
        $ready = @($pending.Keys | Where-Object {
            $name = $_
            @($pending[$name].deps | Where-Object { $pending.ContainsKey($_) }).Count -eq 0
        } | Sort-Object)
        if ($ready.Count -eq 0) { throw 'Could not determine the import order.' }
        foreach ($name in $ready) {
            Write-Host "Compiling $name ($($pending.Count) remaining)"
            & elan run leanprover/lean4:v4.36.0 lean -o (Join-Path $build "$name.olean") $pending[$name].file.Name
            if ($LASTEXITCODE -ne 0) { throw "Compilation failed: $name" }
            $pending.Remove($name)
        }
    }
} finally {
    Set-Location $root
}
Write-Host 'Compilation complete.'
```
