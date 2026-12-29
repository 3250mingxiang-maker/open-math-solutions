"""Check the freely reduced search path and generate the Lean proof for p = 3.
Read cube_path.txt and replace the generated section of partial.lean.
"""
from pathlib import Path

def inv(w):
    return w[::-1].swapcase()

def free(w):
    z = ''
    for x in w:
        z = z[:-1] if z and z[-1] == inv(x) else z+x
    return z

def lean(w):
    return ' * '.join(c.lower()+('⁻¹' if c.isupper() else '') for c in w) or '1'

def steps():
    lines = Path("cube_path.txt").read_text(encoding='ascii').splitlines()
    w = lines[1]
    assert w == 'abcd'*3
    path = []
    for line in lines[2:]:
        i,j,m,out = line.split()
        i,j,m = int(i),int(j),int(m)
        out = '' if out == 'done' else out
        u=w[:i]
        r=(w+w)[i:i+j]
        assert (w+w)[i:i+m]==(r*3)[:m]
        assert any((r.count(x)-r.count(x.upper()))==0 for x in 'abcd')
        s=free(inv(r*3)+w[i:]+u)
        c=s[:(len(s)-len(out))//2]
        assert s==c+out+inv(c)
        assert free(u+r*3+c+out+inv(c)+inv(u))==w
        path.append((w,out,r,u,c))
        w=out
    assert w=='' and len(path)==14
    # Also test the rank-three orbit certificate. Project a,b,c,d to the
    # two coordinates transverse to the x1-line as in Section 5.2.
    def transverse(r):
        e = {x:r.count(x)-r.count(x.upper()) for x in 'abcd'}
        return ((e['b']-e['d'])%3,(e['a']-e['c'])%3)
    assert transverse('abcd')==(0,0)
    assert all(transverse(r)!=(0,0) for _,_,r,_,_ in path)
    return path

proof = r"""
-- BEGIN generated proof of the three case
private theorem cube_step {M : Type*} [Group M] (u c : M) {r v w : M}
    (hr : r ^ 3 = 1) (hv : v = 1)
    (he : w = u * r ^ 3 * c * v * c⁻¹ * u⁻¹) : w = 1 := by
  rw [he, hr, hv]
  group

set_option maxHeartbeats 3000000 in
private theorem cube_word (hG : IsPGroup 3 G)
    (A B C D : Subgroup G) (hA : Good 3 A) (hB : Good 3 B)
    (hC : Good 3 C) (hD : Good 3 D) (a b c d : G)
    (haB : a ∈ B) (haC : a ∈ C) (haD : a ∈ D)
    (hbA : b ∈ A) (hbC : b ∈ C) (hbD : b ∈ D)
    (hcA : c ∈ A) (hcB : c ∈ B) (hcD : c ∈ D)
    (hdA : d ∈ A) (hdB : d ∈ B) (hdC : d ∈ C) :
    (a * b * c * d) ^ 3 = 1 := by
  have nB := good_normal Nat.prime_three hG hB
  have nD := good_normal Nat.prime_three hG hD
  have ra := hB.2 a haB
  have rab := hC.2 _ (C.mul_mem haC hbC)
  have rB := hA.2 _ (A.inv_mem hbA)
  have rAbcdB := hB.2 _ (B.mul_mem (B.inv_mem haB)
    (nB.conj_mem _ (B.mul_mem hcB hdB) b))
  have rbDC := hA.2 _ (A.mul_mem (A.mul_mem hbA (A.inv_mem hdA)) (A.inv_mem hcA))
  have rcdA := hB.2 _ (B.mul_mem (B.mul_mem hcB hdB) (B.inv_mem haB))
  have rc := hA.2 c hcA
  have rCAb := hD.2 _ (D.mul_mem (D.mul_mem (D.inv_mem hcD) (D.inv_mem haD)) hbD)
  have rBacdBaD := hD.2 _ (D.mul_mem (D.mul_mem (D.mul_mem (D.inv_mem hbD) haD) hcD)
    (nD.conj_mem _ (D.mul_mem (D.inv_mem hbD) haD) d))
  have rCdAbD := hD.2 _ (D.mul_mem (D.inv_mem hcD)
    (nD.conj_mem _ (D.mul_mem (D.inv_mem haD) hbD) d))
  have rdBa := hC.2 _ (C.mul_mem (C.mul_mem hdC (C.inv_mem hbC)) haC)
  have rDAbD := hC.2 _ (C.mul_mem (C.mul_mem
    (C.mul_mem (C.inv_mem hdC) (C.inv_mem haC)) hbC) (C.inv_mem hdC))
  have rd := hA.2 d hdA
  have h14 : (1 : G) = 1 := rfl
"""

for i,(w,v,r,u,c) in reversed(list(enumerate(steps()))):
    lhs = lean(w) if i else '(a * b * c * d) ^ 3'
    proof += f'  have h{i} : {lhs} = 1 :=\n    cube_step ({lean(u)}) ({lean(c)}) r{r} h{i+1} (by simp [pow_three, mul_assoc])\n'
proof += r"""  exact h0

/-- The exact conclusion for p = 3 with the sharp bound 27. -/
theorem kourovka_three (hG : IsPGroup 3 G)
    (hs : ∃ H : Subgroup G, H.index = 3 ∧ ∀ x ∈ H, x ^ 3 = 1) :
    ∃ K : Subgroup G, K.Characteristic ∧ (∀ x ∈ K, x ^ 3 = 1) ∧ K.index ≤ 27 := by
  apply bounded_of_product Nat.prime_three hG hs 3
  intro H hH x hx
  have h := cube_word hG _ _ _ _ (hH 0) (hH 1) (hH 2) (hH 3) (x 0) (x 1) (x 2) (x 3)
    (hx 0 1 (by decide)) (hx 0 2 (by decide)) (hx 0 3 (by decide))
    (hx 1 0 (by decide)) (hx 1 2 (by decide)) (hx 1 3 (by decide))
    (hx 2 0 (by decide)) (hx 2 1 (by decide)) (hx 2 3 (by decide))
    (hx 3 0 (by decide)) (hx 3 1 (by decide)) (hx 3 2 (by decide))
  change (x 0 * (x 1 * (x 2 * (x 3 * 1)))) ^ 3 = 1
  simpa only [mul_one, mul_assoc] using h

#print axioms kourovka_three
-- END generated proof of the three case
"""
dest=Path('partial.lean')
src=dest.read_text(encoding='utf-8')
beg=src.find('-- BEGIN generated')
end=src.index('#print axioms coordinates')
dest.write_text(src[:beg if beg>=0 else end].rstrip()+'\n'+proof+'\n'+src[end:],encoding='utf-8')
print("Checked 14 free-group reductions and generated the p = 3 proof.")
