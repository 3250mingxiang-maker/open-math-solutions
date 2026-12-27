param([ValidateSet(1, 2)][int]$Threads = 2)
$ErrorActionPreference = 'Stop'
$repo = 'E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_NUM_THREADS = "$Threads"
$env:TMP = $PSScriptRoot
$env:TEMP = $PSScriptRoot
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$file = Join-Path $PSScriptRoot 'partial.lean'
Push-Location -LiteralPath $repo
try {
    lake env lean "-j$Threads" $file
    $status = $LASTEXITCODE
} finally {
    Pop-Location
}
exit $status
