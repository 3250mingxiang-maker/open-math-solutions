"""Run the Kourovka 21.26 partial-result checks. No imports from the submission."""
if not __debug__:
    raise RuntimeError("assertions required")

import argparse
from hashlib import sha256
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
STATEMENT = "71a06f2bc81c3b2093bdf51fc9fe7f5fa07426e1c85a56e7c9714830c4104774"
STANDARD = "[propext, Classical.choice, Quot.sound]"
NO_AXIOMS = {"SylowTransfer.minima_cofinal", "SylowPower.blank_detect",
             "SylowAssembly.prepend_injective", "SylowWeights.triple_nonempty"}
SUBSETS = {
    "SylowTransfer.mem_conjSub": "[propext, Quot.sound]",
    "SylowTransfer.map_conjSub": "[propext, Quot.sound]",
    "SylowTransfer.cosetFix_conj": "[propext, Quot.sound]",
    "SylowTransfer.map_restrict": "[propext, Quot.sound]",
    "SylowTransfer.under_hereditary": "[propext, Quot.sound]",
    "SylowEdges.separate": "[propext]",
    "SylowEdges.no_change": "[propext]",
    "SylowSigns.same_sign": "[propext]",
    "SylowSigns.projective_triple": "[propext, Quot.sound]",
    "LocalObstruction.last_pairs": "[propext]",
    "LocalObstruction.three_pairs": "[propext, Quot.sound]",
    "LocalObstruction.six_pairs": "[propext, Quot.sound]",
    "SylowPower.over_transitive": "[propext, Quot.sound]",
    "SylowPower.conjugated_iff": "[propext, Quot.sound]",
    "SylowPower.coprime_meeting": "[propext, Quot.sound]",
    "SylowPower.paint_eq": "[propext, Quot.sound]",
    "SylowAssembly.power_embedding": "[propext, Quot.sound]",
    "SylowAssembly.guards_empty": "[propext, Quot.sound]",
    "SylowOdd.restricted_period": "[propext, Quot.sound]",
    "SylowAssembly.element_group": "[propext]",
    "SylowAssembly.module_fixed": "[propext, Quot.sound]",
    "SylowAssembly.module_inner": "[propext, Quot.sound]",
    "SylowAssembly.module_images": "[propext, Quot.sound]",
    "SylowAssembly.lift_apart": "[propext, Quot.sound]",
    "SylowLinear.fix_span": "[propext, Quot.sound]",
    "SylowLinear.fix_copies": "[propext, Quot.sound]",
    "SylowLinear.module_action": "[propext, Quot.sound]",
    "SylowAssembly.module_sum": "[propext, Quot.sound]",
    "SylowPower.no_swap": "[propext]",
    "SylowPower.two_other": "[propext]",
    "SylowPower.no_ternary_shift": "[propext, Quot.sound]",
    "SylowPower.fix_components": "[propext, Quot.sound]",
    "SylowPower.sameCell_swap": "[propext, Quot.sound]",
    "SylowLayer.tower_minimum": "[propext, Quot.sound]",
    "SylowFlags.unique_factors": "[propext, Quot.sound]",
    "SylowFlags.split_cell": "[propext, Quot.sound]",
    "SylowBlocks.side_le_local": "[propext, Quot.sound]",
    "SylowBlocks.local_le_first": "[propext, Quot.sound]",
    "SylowBlocks.side_conj": "[propext, Quot.sound]",
    "SylowBlocks.same_image": "[propext, Quot.sound]",
    "SylowBlocks.swap_in_orbit": "[propext, Quot.sound]",
    "SylowBlocks.free_transport": "[propext, Quot.sound]",
    "SylowAssembly.module_zero": "[propext, Quot.sound]",
    "SylowAssembly.kernel_additive": "[propext, Quot.sound]",
    "SylowAssembly.shift_back": "[propext, Quot.sound]",
    "SylowAssembly.conj_back": "[propext, Quot.sound]",
    "SylowAssembly.detects_image": "[propext, Quot.sound]",
    "SylowBinary.triple_zero": "[propext]",
    "SylowBinary.code_total": "[propext, Quot.sound]",
    "SylowBinary.code_inj": "[propext, Quot.sound]",
    "SylowAssembly.cyclic_powers": "[propext]",
    "SylowAssembly.comm_square": "[propext]",
    "SylowAssembly.comm_ker": "[propext, Quot.sound]",
    "SylowFailure.period_large": "[propext, Quot.sound]",
    "SylowFailure.large_rank": "[propext]",
    "SylowFailure.from_top": "[propext]",
    "SylowFailure.end_apply": "[propext, Quot.sound]",
    "SylowFailure.inside_comm": "[propext, Quot.sound]",
    "SylowFailure.once_square": "[propext, Quot.sound]",
    "SylowAssembly.killed_normal": "[propext]",
    "SylowAbelian.separates_eq": "[propext, Quot.sound]",
    "SylowAbelian.reg_move": "[propext, Quot.sound]",
    "SylowAbelian.commute_apply": "[propext, Quot.sound]",
    "SylowWeights.product_seven": "[propext, Quot.sound]",
    "SylowWeights.shift_count": "[propext, Quot.sound]",
    "SylowAbelian.large_power": "[propext, Quot.sound]",
    "SylowAbelian.seven_power": "[propext, Quot.sound]",
    "SylowAssembly.left_surjective": "[propext, Quot.sound]",
    "SylowAssembly.right_surjective": "[propext, Quot.sound]",
    "SylowAssembly.matching_kernel": "[propext, Quot.sound]",
}
STAGES = ("lean", "python", "groups", "catalog", "audit")
SOURCE = ("Partial.lean", "Reduction.lean", "Obstruction.lean", "Power.lean",
          "Layer.lean", "Pairing.lean", "Flips.lean", "Signs.lean", "Edges.lean",
          "Matching.lean", "Trace.lean", "Transport.lean", "Rank.lean", "Parity.lean",
          "Flags.lean", "Blocks.lean", "Completion.lean", "Integration.lean", "Structure.lean",
          "OddAction.lean", "Commutation.lean", "SimpleLayers.lean",
          "CommutingLinear.lean", "OddLifting.lean", "FiveTower.lean", "Faithful.lean", "Degree.lean", "Core.lean",
          "EightCores.lean", "Binary.lean", "BlockKernel.lean", "BinaryCover.lean",
          "MatrixSpace.lean", "Eight.lean", "Failure.lean", "Sharp.lean", "ActiveOrder.lean",
          "SmallIndex.lean", "SmallImage.lean", "SquareDegree.lean", "DimensionTest.lean",
          "PairTorsion.lean", "ShortOrbits.lean", "MovingCenter.lean", "OnceDegree.lean",
          "Abelian.lean", "Weights.lean", "LocalFields.lean", "Ternary.lean", "AbelianFields.lean",
          "ActionSeries.lean", "ArithmeticDegree.lean", "WeightBounds.lean", "Matched.lean",
          "CyclicLayer.lean", "Nilpotent.lean")
DEPENDS = {"Completion": ["Reduction", "Power"],
           "Integration": ["Reduction", "Power", "Completion"],
           "Structure": ["Integration"],
           "OddAction": ["Power"],
           "Commutation": ["Structure","OddAction"],
           "SimpleLayers": ["Commutation"],
           "OddLifting": ["SimpleLayers","CommutingLinear"],
           "FiveTower": ["OddLifting","Partial"],
           "Faithful": ["FiveTower"],
           "Degree": ["Faithful"],
           "Core": ["Degree"],
           "EightCores": ["Core"],
           "Binary": ["EightCores"],
           "BlockKernel": ["Binary"],
           "BinaryCover": ["BlockKernel"],
           "MatrixSpace": ["BinaryCover"],
           "Eight": ["MatrixSpace"],
           "Failure": ["Eight"],
           "Sharp": ["Failure"],
           "ActiveOrder": ["Sharp"],
           "SmallIndex": ["ActiveOrder"],
           "SmallImage": ["SmallIndex"],
           "SquareDegree": ["SmallImage"],
           "DimensionTest": ["SquareDegree"],
           "PairTorsion": ["ActiveOrder"],
           "ShortOrbits": ["DimensionTest","PairTorsion"],
           "MovingCenter": ["ShortOrbits"],
           "OnceDegree": ["MovingCenter"],
           "Abelian": ["PairTorsion"],
           "Weights": ["SmallImage"],
           "LocalFields": ["Weights","Abelian"],
           "Ternary": ["LocalFields"],
           "AbelianFields": ["Ternary"],
           "ActionSeries": ["AbelianFields"],
           "ArithmeticDegree": ["OnceDegree","ActionSeries"],
           "WeightBounds": ["ArithmeticDegree"],
           "Matched": ["ActionSeries"],
           "CyclicLayer": ["Matched"],
           "Nilpotent": ["CyclicLayer"]}
MODULES = {m for dependencies in DEPENDS.values() for m in dependencies}
CONCLUSIONS = {
    "Reduction": "diagonal_of_inputs",
    "Integration": "diagonal",
    "Structure": "structural_diagonal",
    "Commutation": "reduced_diagonal",
    "SimpleLayers": "cells_diagonal",
    "Faithful": "faithful_diagonal",
    "ActionSeries": "outside_diagonal",
}
RESTRICTED = (
    ("FiveTower", "tower_diagonal", "FiveSeries"),
    ("ActionSeries", "action_diagonal", "ActionSeries"),
    ("Nilpotent", "middle_diagonal", "alternatingMiddle"),
)
THREAD_KEYS = ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
               "NUMEXPR_NUM_THREADS", "LEAN_NUM_THREADS")
PYTHON = [sys.executable, "-B", "-u"]


def say(*values):
    line = " ".join(map(str,values))
    print(line,flush=True)
    if log:
        print(line,file=log,flush=True)


def run(cmd, cwd=HERE, *, save=None, leanlog=None, env=None):
    say("$", subprocess.list2cmdline(list(map(str,cmd))))
    r = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="strict", env=env)
    # GAP output sometimes has trailing blanks before a forced line break.
    # Keep deterministic text logs without weakening the Lean stdout check.
    cleaned = "".join(line.rstrip()+"\n" for line in r.stdout.splitlines())
    if save:
        (HERE/save).write_text(cleaned,encoding="utf-8")
    if leanlog is not None:
        leanlog.write(r.stdout)
        leanlog.flush()
    if r.stdout:
        say(cleaned.rstrip())
    r.check_returncode()
    return r.stdout


def guard():
    # Check the actual entry points with assertions disabled. No costly
    # calculation or optional imports may be reached under -O.
    scripts = sorted(HERE.glob("*.py"))
    assert scripts and Path(__file__).resolve() in scripts
    for f in scripts:
        code = f.read_text(encoding="utf-8")
        assert re.search(r'^if not __debug__:\s+raise RuntimeError\("assertions required"\)',
                         code, re.M), f
        r = subprocess.run([sys.executable,"-O","-B",str(f)], cwd=HERE,
                           capture_output=True, timeout=15,encoding="utf-8")
        assert r.returncode != 0 and not r.stdout, f
        assert r.stderr.rstrip().endswith("RuntimeError: assertions required"), f
    say("Checked -O rejection for",len(scripts),"Python entry points.")
    original = (HERE/"original.lean").read_bytes().replace(b"\r\n", b"\n")
    assert sha256(original).hexdigest() == STATEMENT
    say("Unmodified problem statement SHA256 (LF)", STATEMENT)


def check_lean(reference):
    if reference is None:
        reference = next((s for s in [Path("/tmp/formal-conjectures"),
                          Path("/workspace/oms-tools/formal-conjectures")]
                          if (s/"lean-toolchain").exists()), None)
    if reference is None:
        raise RuntimeError("set FORMAL_CONJECTURES or pass --reference PATH")
    ref = Path(reference).expanduser().resolve()
    src = ref / "FormalConjectures/Kourovka/21_26.lean"
    assert sha256(src.read_bytes().replace(b"\r\n",b"\n")).hexdigest()==STATEMENT
    # Compare the actual text of the conclusion, including binder order.
    # These implications have additional hypotheses, recorded in solution.md.
    target = src.read_text(encoding="utf-8").split("theorem kourovka_21_26 :",1)[1]
    target = target.split(" := by",1)[0].strip()
    assert target.startswith("∀ (G : Type)") and target.endswith(".toMonoidHom)")
    assert set(CONCLUSIONS) <= {Path(name).stem for name in SOURCE}
    for module, decl in CONCLUSIONS.items():
        txt = (HERE/(module+".lean")).read_text(encoding="utf-8")
        marker = "\ntheorem "+decl+" "
        assert txt.count(marker)==1, (module,decl)
        header = txt.split(marker,1)[1].split(" :=",1)[0]
        assert header.endswith(" :\n    "+target), (module,decl)
    say("Matched the literal upstream conclusion in",len(CONCLUSIONS),
        "conditional reductions.")
    # Only the indicated class restriction is inserted.
    for module, decl, restriction in RESTRICTED:
        assert module+".lean" in SOURCE
        variant = target.replace("Nontrivial G →", f"Nontrivial G → {restriction} G →")
        assert variant.count(restriction+" G →")==1
        txt = (HERE/(module+".lean")).read_text(encoding="utf-8")
        assert txt.count(f"\ntheorem {decl} :\n    "+variant+" := by\n")==1
        say("Matched upstream with the single",restriction,"restriction.")
    say("Reference",ref)
    version = run(["lake","env","lean","-j2","--version"],ref)
    assert "Lean (version 4.36.0," in version
    assert {p.name for p in HERE.glob("*.lean")} == {"original.lean",*SOURCE}
    names = []
    # Build the local prerequisites in a fresh directory. Never accept
    # an old object file as evidence for the connection between the proofs.
    (HERE/"tmp").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=HERE/"tmp") as objects, \
            (HERE/"lean.log").open("w",encoding="utf-8") as out:
        for filename in SOURCE:
            path = HERE/filename
            txt = path.read_text(encoding="utf-8")
            assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|"
                                 r"implemented_by|sorryAx|ofReduceBool|ofReduceNat|"
                                 r"run_tac|run_cmd|extern)\b",txt), path
            imports = DEPENDS.get(path.stem,["FormalConjecturesUtil"])
            assert re.findall(r"^import\s+(\S+)",txt,re.M)==imports
            want = re.findall(r"^#print axioms\s+(\S+)\s*$",txt,re.M)
            decl = re.findall(r"^(?:theorem|lemma) +(\w+)",txt,re.M)
            assert want and decl==[s.split(".")[-1] for s in want],(decl,want)
            names.extend(want)
            cmd = ["lake","env","lean","-j2"]
            env = os.environ.copy()
            if path.stem in MODULES:
                cmd.extend(["-R",HERE,"-o",Path(objects)/(path.stem+".olean")])
            if path.stem in DEPENDS:
                assert all((Path(objects)/(m+".olean")).is_file() for m in imports)
                env["LEAN_PATH"] = objects
                if os.environ.get("LEAN_PATH"):
                    env["LEAN_PATH"] += os.pathsep+os.environ["LEAN_PATH"]
            result = run([*cmd,str(path)],ref,leanlog=out,env=env)
            # Reject warnings, skipped declarations and any other axiom.
            expected = [
                (f"'{name}' does not depend on any axioms" if name in NO_AXIOMS
                 else f"'{name}' depends on axioms: {SUBSETS.get(name,STANDARD)}")
                for name in want]
            assert result.splitlines()==expected, filename
    assert len(names)==len(set(names))
    assert (NO_AXIOMS | set(SUBSETS)) <= set(names)
    say(len(names),"partial declarations compiled,",len(NO_AXIOMS),
        "without axioms,",len(SUBSETS),"with proper subsets and the rest with exactly",STANDARD)


def catalog():
    if os.name=="nt":
        cc = os.environ.get("CC")
        if cc is None:
            prefix = Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())
            compiler = [prefix/"bin/clang.exe","-fuse-ld=lld","--sysroot="+str(prefix),
                        "-L"+str(prefix/"lib"),"-rtlib=compiler-rt"]
        else:
            compiler = [cc]
        output = "engine.dll"
    else:
        compiler = [os.environ.get("CC","cc"),"-fPIC"]
        output = "engine.so"
    run([*PYTHON,"catalog.py"],save="catalog.log")
    run([*compiler,"-std=c99","-O3","-Wall","-Wextra","-shared","engine.c","-o",output])
    run([*PYTHON,"explore.py"],save="search.log")
    run([*PYTHON,"audit.py"],save="audit.log")


def arithmetic(cuda):
    for item in ("obstruction", "wreath", "bounds", "rank4 3", "rank4 5",
                 "extended_bounds", "structural_bounds", "six_bounds", "final_bounds",
                 "geometry_cpu", "signed_labels", "psl2_cells", "outer_cells",
                 "outer_bounds", "noncore8", "scalar_bounds", "nilpotent_bounds",
                 "core_bounds", "a5_fiber", "line_lists", "semilinear_bounds",
                 "pair_choices", "alternating", "linked", "paired_layers", "degree36",
                 "odd_degree", "tower", "refined", "adaptive", "quaternion", "tensor_bounds",
                 "triality", "a5_words", "a5_tokens", "type_a", "type_a_local", "a5_parity",
                 "classical", "classical_local", "exceptional", "a5_degree", "a5_blocks",
                 "auxiliary", "binary6", "matched"):
        name,*args = item.split()
        out = None
        if name=="rank4":
            out = "rank4_F"+args[0]+".log"
        if name in ("psl2_cells","structural_bounds","six_bounds","final_bounds"):
            out = name+".log"
        run([*PYTHON,name+".py",*args],save=out)
    if cuda:
        for script in ("rank3_gpu.py", "orbit7.py", "geometry_cpu.py"):
            run([*PYTHON,script])


def groups():
    gap = os.environ.get("GAP","gap")
    if not shutil.which(gap):
        raise RuntimeError("GAP with CTblLib and PrimGrp must be on PATH or given via GAP")
    for f,expected in [
            ("audit_groups", "Independent permutation and linear checks passed."),
            ("audit_noncore","noncore examples passed"),
            ("audit_pairs","paired-plane audit passed"),
            ("audit_a5","S5 fiber checks passed"),
            ("audit_alternating","alternating checks passed"),
            ("audit_linked","rank-nine example passed"),
            ("audit_layers","paired layers passed"),
            ("audit_degree36","degree 36 passed"),
            ("audit_edges","edge example passed"),
            ("audit_odd","odd degree checks passed"),
            ("audit_tower","tower checks passed"),
            ("audit_refined","refined blocks passed"),
            ("audit_adaptive","adaptive checks passed"),
            ("audit_quaternion","quaternion checks passed"),
            ("audit_triality","triality checks passed"),
            ("audit_a5words","a5words checks passed"),
            ("audit_a5tokens","a5tokens checks passed"),
            ("audit_typea","typea checks passed"),
            ("audit_parity","parity checks passed"),
            ("classical_flags","classical flags passed"),
            ("audit_classical","inner classical tests passed"),
            ("audit_exceptional","exceptional checks passed"),
            ("audit_degree","degree checks passed"),
            ("audit_blocks","block checks passed"),
            ("audit_auxiliary","auxiliary checks passed"),
            ("audit_binary6","binary six checks passed"),
            ("audit_matched","matched extension checks passed"),
            ("simple_cases","simple cases passed"),
            ("audit_extensions","independent extension checks passed"),
            ("sporadic","sporadic bounds passed"),
            ("audit_sporadic","sporadic audit passed")]:
        s = run([gap,"-q","-A","--quitonbreak",f+".g"],save=f+".log")
        assert s.rstrip().endswith(expected) and "Error," not in s and "Syntax warning" not in s
        if f=="audit_extensions":
            assert s.count("\naudited ")==47
            assert s.count("audit flags ")==3 and "audit orthogonal maximum 473/512" in s
        if f=="audit_sporadic":
            assert s.count("certified ")==17 and s.count("involutions 6143")==2


def main():
    global log
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference",default=os.environ.get("FORMAL_CONJECTURES"))
    parser.add_argument("--only",choices=STAGES,nargs="+",help="select stages, still checks -O")
    parser.add_argument("--cuda",action="store_true",help="add optional CUDA replays")
    a = parser.parse_args()
    todo = set(a.only or STAGES)
    assert not a.cuda or "python" in todo
    for k in THREAD_KEYS:
        os.environ[k]="2"
    os.environ["PYTHONUTF8"]="1"
    os.environ["PYTHONDONTWRITEBYTECODE"]="1"
    os.environ["CUDA_CACHE_PATH"]=str(HERE/"cuda_cache")
    log = None if a.only else (HERE/"reproduce.log").open("w",encoding="utf-8")
    try:
        say("Kourovka 21.26 partial verification with Python",sys.version.split()[0])
        guard()
        if "lean" in todo:
            check_lean(a.reference)
        if "python" in todo:
            arithmetic(a.cuda)
        if "groups" in todo:
            groups()
        if "catalog" in todo:
            catalog()
        if "audit" in todo:
            run([*PYTHON,"independent_audit.py"],save="independent_audit.log")
            run([*PYTHON,"triality_audit.py"],save="triality_audit.log")
            run([*PYTHON,"type_a_audit.py"],save="type_a_audit.log")
            run([*PYTHON,"classical_audit.py"],save="classical_audit.log")
            run([*PYTHON,"exceptional_audit.py"],save="exceptional_audit.log")
            run([*PYTHON,"a5_degree_audit.py"],save="a5_degree_audit.log")
            run([*PYTHON,"a5_blocks_audit.py"],save="a5_blocks_audit.log")
            run([*PYTHON,"auxiliary_audit.py"],save="auxiliary_audit.log")
            run([*PYTHON,"binary6_audit.py"],save="binary6_audit.log")
            run([*PYTHON,"matched_audit.py"],save="matched_audit.log")
        say("All requested partial-result checks passed.")
    finally:
        if log:
            log.close()


if __name__=="__main__":
    main()
