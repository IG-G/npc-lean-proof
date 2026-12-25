# Kompilacja

Zainstaluj [elan](https://lean-lang.org/install/) i Lean 4.36.0, a następnie uruchom poniższe polecenia w PowerShellu z katalogu repozytorium:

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
        if ($ready.Count -eq 0) { throw 'Nie udało się ustalić kolejności importów.' }
        foreach ($name in $ready) {
            Write-Host "Kompilowanie $name ($($pending.Count) pozostało)"
            & elan run leanprover/lean4:v4.36.0 lean -o (Join-Path $build "$name.olean") $pending[$name].file.Name
            if ($LASTEXITCODE -ne 0) { throw "Błąd kompilacji: $name" }
            $pending.Remove($name)
        }
    }
} finally {
    Set-Location $root
}
Write-Host 'Kompilacja zakończona.'
```

Pliki wynikowe zostaną zapisane w katalogu `.lean-build`.

