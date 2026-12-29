$ErrorActionPreference = 'Stop'
$here = $PSScriptRoot
$cache=Join-Path $here 'leancheck6'
New-Item -ItemType Directory -Path $cache -Force | Out-Null
$oldPath = $env:LEAN_PATH
Push-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
try {
    $env:LEAN_PATH=$cache
    foreach ($name in @('Partial','OnePair','Grow','Middle','Shift','Absorb','Flow')) {
        $argsForLean=@('-j1',"--root=$here")
        if ($name -eq 'Partial') { $argsForLean+=@('-o',"$cache\Partial.olean") }
        $log=Join-Path $cache "$name.log"
        & lake env lean @argsForLean "$here\$name.lean" | Tee-Object -FilePath $log
        if ($LASTEXITCODE -ne 0) { throw "Lean failed on $name" }
        if (Select-String -LiteralPath $log -Pattern 'sorryAx|error:') { throw "Invalid report on $name" }
        Write-Output "PASS $name"
    }
} finally {
    Pop-Location
    $env:LEAN_PATH=$oldPath
}
