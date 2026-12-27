"""Run all exact numerical checks in this directory, writing verification.txt."""
import os
from pathlib import Path
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
import subprocess
import sys

HERE=Path(__file__).resolve().parent
SCRIPTS=("atlas_scan.py", "explore.py", "alternating.py", "classical.py",
         "linear.py", "high_rank.py", "orthogonal.py", "unitary.py",
         "symplectic.py", "small_orthogonal.py", "direct.py")


def main():
    env=dict(os.environ, TMP=str(HERE), TEMP=str(HERE), PYTHONDONTWRITEBYTECODE="1",
             PYTHONUTF8="1", PYTHONHASHSEED="0")
    env.pop("PYTHONOPTIMIZE",None)
    with (HERE/"verification.txt").open("w",encoding="utf8") as log:
        log.write(sys.version+"\n")
        for script in SCRIPTS:
            result=subprocess.run([sys.executable,"-B",script],cwd=HERE,env=env,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                  text=True,encoding="utf8")
            log.write("\n> python -B "+script+"\n"+result.stdout+"Exit "+str(result.returncode)+"\n")
            log.flush()
            print(script,"exit",result.returncode,flush=True)
            if result.returncode:
                print(result.stdout,file=sys.stderr)
                raise SystemExit(result.returncode)
    print("All",len(SCRIPTS),"numerical checks passed. See verification.txt.")


if __name__=="__main__":
    main()
