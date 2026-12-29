param(
    [string]$Repo = 'E:\AI\open-math-hunter\datasets\formal-conjectures'
)
$ErrorActionPreference = 'Stop'
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$env:LEAN_NUM_THREADS = '2'
$env:TEMP = $PSScriptRoot
$env:TMP = $PSScriptRoot
$proof = Join-Path $PSScriptRoot 'solution.lean'
$log = Join-Path $PSScriptRoot 'lean_check.log'
$source = Join-Path $Repo 'FormalConjectures\Kourovka\19_108.lean'
$reference = [IO.File]::ReadAllText($source).Replace("`r`n","`n")
$solution = [IO.File]::ReadAllText($proof).Replace("`r`n","`n")
$claim = ($reference -split 'theorem kourovka_19_108 :',2)[1]
$claim = ($claim -split ':= by',2)[0].Trim()
if (!$solution.Contains("¬ ($claim) :=")) { throw 'The exact negation was not found.' }
if ($solution -match '\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b') {
    throw 'An excluded declaration or tactic appeared.'
}
Push-Location -LiteralPath $Repo
try {
    $result = & lake env lean -j2 $proof 2>&1
    $code = $LASTEXITCODE
    $result | Set-Content -LiteralPath $log -Encoding utf8
    $result
    if ($code -ne 0) { throw "Lean exited with code $code" }
    $joined = ($result -join ' ') -replace '\s+', ' '
    if ($joined -notmatch 'not_kourovka_19_108.+depends on axioms: \[propext, Classical.choice, Quot.sound\]') {
        throw 'Check the axiom report.'
    }
    Write-Output 'Verified exact negation and standard axioms.'
} finally {
    Pop-Location
}
