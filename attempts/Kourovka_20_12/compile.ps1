param([string]$Source = "consequences.cpp")
$ErrorActionPreference='Stop'
$env:TMP=$PSScriptRoot
$env:TEMP=$PSScriptRoot
$setup='D:\Microsoft Visual Studio\18\BuildTools\VC\Auxiliary\Build\vcvars64.bat'
Push-Location -LiteralPath $PSScriptRoot
try {
    & $env:ComSpec /d /c ('call "' + $setup + '" >nul && cl /nologo /O2 /MD /EHsc /std:c++17 /LD ' + $Source + ' /link /INCREMENTAL:NO')
    $status=$LASTEXITCODE
} finally { Pop-Location }
exit $status
