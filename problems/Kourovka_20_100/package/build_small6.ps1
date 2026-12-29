$ErrorActionPreference = "Stop"
$env:TMP="$PWD"
$env:TEMP="$PWD"
$dir=Join-Path $HOME '.elan\toolchains\leanprover--lean4---v4.36.0'
& "$dir\bin\clang.exe" --sysroot="$dir" -fuse-ld=lld -I"$dir\include\clang" -Ilocalmath/gmpy2 -shared -O3 -o small6.dll small6.c .\localmath\gmpy2.libs\gmp.lib -rtlib=compiler-rt -lunwind
if ($LASTEXITCODE -ne 0) { throw "Compilation failed" }


