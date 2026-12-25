# Build

Install [elan](https://lean-lang.org/install/), then run these commands in PowerShell from the repository root to install Lean 4.36.0 and compile all modules:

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

The compiled files are written to `.lean-build`.
