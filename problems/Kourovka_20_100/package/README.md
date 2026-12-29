# Distinct indexed powers in arbitrary groups

[solution.md](solution.md) gives the proof of the theorem with only the needed arguments. The original numbering is retained so that the equations agree with the [complete corrected text](solution_38.md). The [earlier diff](corrections.diff) records the mathematical revisions to the submission. The longer text preserves the research history, including optional arguments in §§9A.2, 22 and 29. Use this guide for the current build. In particular §9A.2 requires a size restriction for the one-double claim. The proof of the theorem handles size two separately.

## Exact arithmetic

The verification environment was Windows x64, Python 3.12.10, gmpy2 2.3.2, python-flint 0.9.0, and the Clang toolchain distributed with Lean 4.36.0. The programs use GMP integers and FLINT prime-field polynomials. Run from this directory in PowerShell, with assertions enabled. The packages must reside below `localmath` for the C build. No compiled candidate DLL is needed. The original research logs for auxiliary experiments are retained for context. The three full sweep logs and the rational checks refer to the audit replay.

```powershell
$env:OMP_NUM_THREADS=$env:MKL_NUM_THREADS=$env:OPENBLAS_NUM_THREADS=$env:NUMEXPR_NUM_THREADS='2'
$env:PYTHONUTF8='1'
python -m pip install --only-binary=:all: --no-deps --target localmath gmpy2==2.3.2 python-flint==0.9.0
.\build_small6.ps1
python -B -u check_core.py
python -B -u thresholds4.py
python -B -u bounds5.py
python -B -u bounds6.py
python -B -u convex6.py
python -B -u full_small6.py
python -B -u full_gap6.py
python -B -u full_diagonal6.py 2 163841
```

Stop on any nonzero exit. The first five Python commands verify analytical inequalities. Either of the last two density certificates suffices. The small-size replay recomputes the integer sieve and all 4,108 witnesses. The gap replay covers 4,715,522 admissible indices, including odd centers. The diagonal replay must verify all 3,104 series rows and 867 exceptions. If no native compiler is available, `python -B -u full_small6.py --portable` uses complete integer rows and takes longer.

The old permanent matrices, rank experiments and counts of earlier open ranges play no role. The manuscript's historical metadata scripts are specific to their original source layout. They are not numerical verifiers for this edited manuscript.

## Partial formalization

With the formal-conjectures repository at the path used for this audit, the following commands build all eight proof modules with Lean 4.36.0. Start in this directory. The loop builds `Partial` before its three clients `OnePair`, `Grow` and `Sections`.

```powershell
$here = (Get-Location).Path
$cache = Join-Path $here ('lean-' + [guid]::NewGuid().ToString('N'))
New-Item -ItemType Directory -Path $cache | Out-Null
$env:LEAN_PATH = $cache
$env:LEAN_NUM_THREADS='2'
Set-Location -LiteralPath 'E:\AI\open-math-hunter\datasets\formal-conjectures'
lake env lean -j2 --version
foreach ($unit in 'Partial','OnePair','Grow','Middle','Shift','Absorb','Flow','Sections') {
    lake env lean -j2 "--root=$here" -o "$cache\$unit.olean" "$here\$unit.lean"
    if ($LASTEXITCODE -ne 0) {throw "Failure in $unit"}
}
```

The seven modules used in [the main text](solution.md) print 45 axiom reports. The auxiliary half-order argument in [the historical text](solution_38.md) uses [Sections.lean](Sections.lean), which prints three more. All 48 reports concern auxiliary results. The [reference statement](original.lean.txt) preserves the repository placeholder verbatim and is outside the proof build. In particular the reduction in `Partial.lean` assumes `PrimeBlocks n`. The dense existence proof, general Fourier and walk estimates, computational sweeps and final assembly remain outside Lean.

