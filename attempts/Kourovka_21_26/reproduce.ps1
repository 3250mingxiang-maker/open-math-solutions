# Thin wrapper for the portable driver. CPU geometry is always checked.
param([switch]$SkipCuda, [switch]$Cuda, [string]$Reference = $env:FORMAL_CONJECTURES)
$ErrorActionPreference = 'Stop'
if ($SkipCuda -and $Cuda) { throw 'Choose at most one of -Cuda and -SkipCuda.' }
$flags = @()
if ($Reference) { $flags += @('--reference', $Reference) }
if ($Cuda) { $flags += '--cuda' }
& python -B -u (Join-Path $PSScriptRoot 'verify.py') @flags
if ($LASTEXITCODE -ne 0) { throw 'Partial verification failed.' }
