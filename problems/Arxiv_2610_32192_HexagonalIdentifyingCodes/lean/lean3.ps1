param([string]$Name='PeriodicReduction')
$ErrorActionPreference = 'Stop'
$attempt=$PWD.Path
$env:PATH="$env:USERPROFILE\.elan\bin;$env:PATH"
$env:LEAN_NUM_THREADS='2'
$env:TMP=$attempt
$env:TEMP=$attempt
Push-Location 'E:\AI\open-math-hunter\datasets\formal-conjectures'
try {
    lake env lean -j2 "$attempt\$Name.lean" *> "$attempt\$Name.round3.log"
    $ec = $LASTEXITCODE
} finally { Pop-Location }
Get-Content -Encoding UTF8 "$attempt\$Name.round3.log" -Tail 45
exit $ec
