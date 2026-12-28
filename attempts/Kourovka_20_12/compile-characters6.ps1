param()
$ErrorActionPreference='Stop'
$here=$PSScriptRoot
$env:TMP="$here\.work"
$env:TEMP=$env:TMP
if (!(Test-Path $env:TMP)) { New-Item -ItemType Directory -Path $env:TMP | Out-Null }
$setup='D:\Microsoft Visual Studio\18\BuildTools\VC\Auxiliary\Build\vcvars64.bat'
Push-Location -LiteralPath $here
try {
    & $env:ComSpec /d /c ('call "' + $setup + '" >nul && cl /nologo /O2 /MD /EHsc /std:c++17 /Fo.work\characters6.obj /Fe.work\characters6.exe characters6.cpp /link /INCREMENTAL:NO')
    $status=$LASTEXITCODE
} finally { Pop-Location }
exit $status

