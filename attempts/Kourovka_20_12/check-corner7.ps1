param([switch]$Resume)
$ErrorActionPreference='Stop'
$here=$PSScriptRoot
$repo='E:\AI\open-math-hunter\datasets\formal-conjectures'
$env:LEAN_NUM_THREADS='1'
$env:PYTHONUTF8='1'
$env:PYTHONHASHSEED='0'
$env:TMP="$here\.work"
$env:TEMP=$env:TMP
$flags=@()
if ($Resume) {$flags+='--resume'}
Push-Location -LiteralPath $repo
try {
    lake env python -B -u "$here\corner7_check.py" @flags
    $status=$LASTEXITCODE
} finally { Pop-Location }
exit $status





