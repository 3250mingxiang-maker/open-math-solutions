param([switch]$SkipCuda)
$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$repo = 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$toolchain = Join-Path $env:USERPROFILE '.elan\toolchains\leanprover--lean4---v4.36.0'
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$env:TEMP = $root
$env:TMP = $root
$env:CUDA_CACHE_PATH = Join-Path $root 'cuda_cache'
$env:OPENBLAS_NUM_THREADS = '2'
$env:MKL_NUM_THREADS = '2'
$env:OMP_NUM_THREADS = '2'
$env:NUMEXPR_NUM_THREADS = '2'
$env:LEAN_NUM_THREADS = '2'
$env:PYTHONUTF8 = '1'
$env:PYTHONDONTWRITEBYTECODE = '1'
function Invoke-CheckedPython {
    param([string]$Script, [string[]]$Options = @())
    Write-Output "python -u $Script $Options"
    & python -u $Script @Options
    if ($LASTEXITCODE -ne 0) { throw "Failure in $Script" }
}
Push-Location -LiteralPath $root
try {
    if (-not (Test-Path -LiteralPath "$root\small2\SHA256SUMS")) {
        Invoke-CheckedPython -Script 'catalog.py'
    }
    & "$toolchain\bin\clang.exe" -O3 -shared -fuse-ld=lld --sysroot="$toolchain" -L"$toolchain\lib" -rtlib=compiler-rt engine.c -o engine.dll
    if ($LASTEXITCODE -ne 0) { throw 'C compilation failed' }
    Invoke-CheckedPython -Script 'explore.py' | Tee-Object -FilePath "$root\search.log"
    Invoke-CheckedPython -Script 'audit.py' | Tee-Object -FilePath "$root\audit.log"
    Invoke-CheckedPython -Script 'obstruction.py'
    Invoke-CheckedPython -Script 'wreath.py'
    Invoke-CheckedPython -Script 'bounds.py'
    foreach ($field in '3','5') {
        Invoke-CheckedPython -Script 'rank4.py' -Options @($field) | Tee-Object -FilePath "$root\rank4_F$field.log"
    }
    Invoke-CheckedPython -Script 'extended_bounds.py'
    Invoke-CheckedPython -Script 'structural_bounds.py'
    Invoke-CheckedPython -Script 'six_bounds.py'
    Invoke-CheckedPython -Script 'final_bounds.py' | Tee-Object -FilePath "$root\final_bounds.log"
    if (-not $SkipCuda) { Invoke-CheckedPython -Script 'rank3_gpu.py' }
    Push-Location -LiteralPath $repo
    try {
        & lake env lean -j2 "$root\Partial.lean" | Tee-Object -FilePath "$root\lean.log"
        if ($LASTEXITCODE -ne 0) { throw 'Lean failed' }
        $lines = @(Get-Content -LiteralPath "$root\lean.log")
        if ($lines.Count -ne 7 -or @($lines | Where-Object { $_ -notmatch "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" }).Count -ne 0) {
            throw 'Unexpected axiom output'
        }
    } finally {
        Pop-Location
    }
    Write-Output 'All requested partial-result checks passed.'
} finally {
    Pop-Location
}
