# Run from any directory. The supplied default uses the checked-out Lean project.
param([string]$FormalRoot = 'E:\AI\open-math-hunter\datasets\formal-conjectures')
$ErrorActionPreference = 'Stop'
$oldPath = $env:PATH
$oldThreads = $env:LEAN_NUM_THREADS
$oldTemp = $env:TEMP
$oldTmp = $env:TMP
$location = Get-Location
try {
    $env:PATH = "$env:USERPROFILE\.elan\bin;$oldPath"
    $env:LEAN_NUM_THREADS = '2'
    $env:TEMP = $PSScriptRoot
    $env:TMP = $PSScriptRoot
    Set-Location -LiteralPath $FormalRoot
    $version = & lake env lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.36\.0,') { throw "Unexpected Lean version $version" }
    $lines = @("$version")
    foreach ($file in @('Reduction.lean','TorusBridge.lean')) {
        $path = Join-Path $PSScriptRoot $file
        if (Select-String -LiteralPath $path -Pattern '^\s*(axiom|opaque)\b|\b(sorry|admit)\b' -Quiet) { throw "Unchecked declaration in $file" }
        $lines += "lake env lean -j2 $file"
        $output = @(& lake env lean -j2 $path)
        $code = $LASTEXITCODE
        $lines += $output
        $lines += "Exit $code"
        if ($code -ne 0) { throw "$file failed with exit $code" }
        $reports = @($output | Where-Object { $_ -match 'depends on axioms' })
        $expected = if ($file -eq 'Reduction.lean') {
            @('power_sieve','four_class_bound','class_mass','class_certificate','abelian_case','finite_space','reduction')
        } else {
            @('avoid_of_power','avoidance_mass','torus_lower_bound','psl2_subfield','psl2_A5','psl2_eleven')
        }
        if ($reports.Count -ne $expected.Count) { throw "Axiom report count failed for $file" }
        foreach ($theorem in $expected) {
            $axioms = if ($theorem -eq 'avoid_of_power') { '[propext, Quot.sound]' } else { '[propext, Classical.choice, Quot.sound]' }
            $suffix = ".$theorem' depends on axioms: $axioms"
            if (@($reports | Where-Object { $_.EndsWith($suffix) }).Count -ne 1) { throw "Axiom check failed for $theorem" }
        }
    }
    [System.IO.File]::WriteAllLines((Join-Path $PSScriptRoot 'lean.log'),[string[]]$lines,[System.Text.UTF8Encoding]::new($false))
    $lines
} finally {
    Set-Location -LiteralPath $location.Path
    $env:PATH = $oldPath
    $env:LEAN_NUM_THREADS = $oldThreads
    $env:TEMP = $oldTemp
    $env:TMP = $oldTmp
}
