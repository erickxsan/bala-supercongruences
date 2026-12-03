"""Generate small left-inverse witnesses for the two rank steps; Lean checks products."""
from fractions import Fraction as F
from pathlib import Path
from rank_check import H,R,d1,d2,B


def inverse(a,mod=None):
    n=len(a)
    def reduce(x):
        return x%mod if mod else F(x)
    m=[[reduce(x) for x in row+[int(i==j) for j in range(n)]] for i,row in enumerate(a)]
    for j in range(n):
        k=next(i for i in range(j,n) if m[i][j])
        m[k],m[j]=m[j],m[k]
        f=pow(m[j][j],-1,mod) if mod else 1/m[j][j]
        m[j]=[reduce(x*f) for x in m[j]]
        for i in range(n):
            if i!=j:
                m[i]=[reduce(x-m[i][j]*y) for x,y in zip(m[i],m[j])]
    return [r[n:] for r in m]


def bezout(a,b):
    if not b:return (1 if a>0 else -1),0
    v,w=bezout(b,a%b)
    return w,v-a//b*w


u,v=bezout(d1,d2)
D=u*d1+v*d2
A=[r+[0] for r in inverse(H[:10])]
B2=[[0]+r for r in inverse(H[1:11])]
L=[[int(u*d1*x+v*d2*y) for x,y in zip(a,b)] for a,b in zip(A,B2)]
assert all(sum(L[i][k]*H[k][j] for k in range(11))==(D if i==j else 0)
           for i in range(10) for j in range(10))

def mat(name,rows,ring):
    vals=','.join(map(str,sum(rows,[])))
    return f"def {name} : Matrix (Fin {len(rows)}) (Fin {len(rows[0])}) ({ring}) := fun i j =>\n  ((#[{vals}] : Array ℤ)[i.val*{len(rows[0])}+j.val]?.getD 0 : ℤ)\n"

parts=['''import AperyTables
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.ZMod

namespace AperyRank
open Matrix AperyInputs AperyTables
set_option maxSynthPendingDepth 128
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
''',f'def bv (i : ℕ) : ℕ := (#{B} : Array ℕ)[i]?.getD 0',
'''theorem apery_values : ∀ i ≤ 14, B i = (bv i : ℚ) :=
  checkB 13 bv (by decide) (by decide) (by decide +kernel)

def integerRows : Matrix (Fin 11) (Fin 10) ℤ := fun i j =>
  ((i.val+1 : ℕ) : ℤ)^(j.val%5) *
    (bv (if j.val<5 then i.val+1 else i.val) : ℤ)
''',mat('leftWitness',L,'ℤ'),
f'''theorem integer_certificate : leftWitness * integerRows =
    ({D} : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ) := by
  have h : ∀ i j : Fin 10, (leftWitness * integerRows) i j =
      (({D} : ℤ) • (1 : Matrix (Fin 10) (Fin 10) ℤ)) i j := by decide +kernel
  exact Matrix.ext (fun i j => h i j)

theorem factor_certificate : ({D} : ℤ) = 2^22 * 3^11 * 5^10 * 7^3 := by norm_num
''',mat('rowsSeven',R,'ZMod 7'),mat('leftSeven',inverse(R,7),'ZMod 7'),
'''private def adjCoeff (column degree : ℕ) : ℤ :=
  match column,degree with
  | 1,0 | 1,2 | 2,2 => -1
  | 1,1 => -2
  | 3,0 => 3
  | 3,1 | 3,2 => 11
  | _,_ => 0

def exceptionalRows : Matrix (Fin 20) (Fin 20) (ZMod 7) := fun i j =>
  if i.val < 16 then
    let n := if i.val/2<7 then i.val/2+1 else 14
    if j.val/10=i.val%2 then (n : ZMod 7)^(j.val%5) *
      (bv (if j.val%10<5 then n else n-1) : ZMod 7) else 0
  else if j.val%5 ≤ i.val-15 then (adjCoeff (j.val/5) (i.val-15-j.val%5) : ZMod 7) else 0

private instance (i j : Fin 20) : Decidable (rowsSeven i j = exceptionalRows i j) := ZMod.decidableEq 7 _ _

theorem rows_match : rowsSeven = exceptionalRows := by
  have h : ∀ i j : Fin 20, rowsSeven i j = exceptionalRows i j := by decide +kernel
  exact Matrix.ext (fun i j => h i j)

private instance (i j : Fin 20) : Decidable ((leftSeven * rowsSeven) i j = (1 : Matrix (Fin 20) (Fin 20) (ZMod 7)) i j) := ZMod.decidableEq 7 _ _

theorem exceptional_certificate : leftSeven * rowsSeven = 1 := by
  have h : ∀ i j : Fin 20, (leftSeven * rowsSeven) i j =
      (1 : Matrix (Fin 20) (Fin 20) (ZMod 7)) i j := by decide +kernel
  exact Matrix.ext (fun i j => h i j)

theorem exceptional_kernel (v : Fin 20 → ZMod 7) (h : exceptionalRows *ᵥ v = 0) : v = 0 := by
  rw [← rows_match] at h
  have hh := congrArg (fun w => leftSeven *ᵥ w) h
  simpa only [Matrix.mulVec_mulVec, exceptional_certificate, Matrix.one_mulVec, Matrix.mulVec_zero] using hh

theorem prime_kernel (p : ℕ) [Fact p.Prime] (hp : 11 ≤ p) (v : Fin 10 → ZMod p)
    (h : (integerRows.map (Int.castRingHom (ZMod p))) *ᵥ v = 0) : v = 0 := by
  let φ := Int.castRingHom (ZMod p)
  let D : ℤ := 2488787804160000000000
  have he : leftWitness.map φ * integerRows.map φ = (D : ZMod p) • (1 : Matrix (Fin 10) (Fin 10) (ZMod p)) := by
    ext i j
    have h' := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => φ (M i j)) integer_certificate
    by_cases hij : i = j <;>
      simpa [D, φ, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, hij, smul_eq_mul] using h'
  have hdigit (i : ℕ) (hi : 0 < i) (hl : i < p) : (i : ZMod p) ≠ 0 :=
    fun e => (Nat.not_dvd_of_pos_of_lt hi hl) ((ZMod.natCast_eq_zero_iff _ _).1 e)
  have hD : (D : ZMod p) ≠ 0 := by
    change ((2488787804160000000000 : ℤ) : ZMod p) ≠ 0
    rw [factor_certificate]
    push_cast
    have h2 := hdigit 2 (by decide) (by omega)
    have h3 := hdigit 3 (by decide) (by omega)
    have h5 := hdigit 5 (by decide) (by omega)
    have h7 := hdigit 7 (by decide) (by omega)
    norm_num only [Nat.cast_ofNat] at h2 h3 h5 h7
    have hprod : (2 : ZMod p)^22 * 3^11 * 5^10 * 7^3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
      (pow_ne_zero _ h5)) (pow_ne_zero _ h7)
    convert hprod using 1; norm_num
  have hh := congrArg (fun w => (leftWitness.map φ) *ᵥ w) h
  change (leftWitness.map φ) *ᵥ ((integerRows.map φ) *ᵥ v) = _ at hh
  rw [Matrix.mulVec_mulVec, he, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hh
  funext i
  exact (mul_eq_zero.mp (congrFun hh i)).resolve_left hD

#print axioms integer_certificate
#print axioms prime_kernel
#print axioms exceptional_kernel
end AperyRank
''']
Path(__file__).resolve().parent.parent.joinpath('AperyRank.lean').write_text('\n'.join(parts), encoding='utf-8')

