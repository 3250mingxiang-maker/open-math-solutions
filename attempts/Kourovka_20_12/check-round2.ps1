param([ValidateSet(1, 2)][int]$Threads = 1, [switch]$Reuse)
$ErrorActionPreference = 'Stop'
$repo = 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_NUM_THREADS = "$Threads"
$env:TMP = $PSScriptRoot
$env:TEMP = $PSScriptRoot
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$oldPath = $env:LEAN_PATH
$env:LEAN_PATH = "$PSScriptRoot" + $(if ($oldPath) { ";$oldPath" } else { "" })
$base = Join-Path $PSScriptRoot 'partial.lean'
$obj = Join-Path $PSScriptRoot 'partial.olean'
$file = Join-Path $PSScriptRoot 'round2.lean'
Push-Location -LiteralPath $repo
try {
    if (-not $Reuse -or -not (Test-Path -LiteralPath $obj) -or
        (Get-Item -LiteralPath $base).LastWriteTime -gt (Get-Item -LiteralPath $obj).LastWriteTime) {
        lake env lean "-j$Threads" -R $PSScriptRoot -o $obj $base
        if ($LASTEXITCODE -ne 0) {exit $LASTEXITCODE}
    }
    lake env lean "-j$Threads" -R $PSScriptRoot $file
    $status = $LASTEXITCODE
} finally {
    $env:LEAN_PATH = $oldPath
    Pop-Location
}
exit $status
