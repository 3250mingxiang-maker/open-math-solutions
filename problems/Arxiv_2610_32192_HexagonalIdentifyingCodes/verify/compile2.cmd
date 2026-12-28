@echo off
set "TEMP=%CD%"
set "TMP=%CD%"
set "VSCMD_SKIP_SENDTELEMETRY=1"
call "D:\Microsoft Visual Studio\18\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul
if errorlevel 1 exit /b 1
cl /std:c++20 /O2 /arch:AVX2 /EHsc /nologo /D_CRT_SECURE_NO_WARNINGS %1.cpp /link /INCREMENTAL:NO /CGTHREADS:1
if errorlevel 1 exit /b 1
