import AperyTowerLipschitz

namespace AperyTowerMatrix
open Matrix Finset Fractions OeisA363986Part23

/-- The low value is integral at precision b and the change from low
to high gains d further digits. -/
def Paired (p d b : ℕ) (L H : ℚ) : Prop :=
  pDvdRat p b L ∧ pDvdRat p (b+d) (H-L)

theorem paired_add {p d b : ℕ} {A B C D : ℚ} (u : Paired p d b A B) (v : Paired p d b C D) :
    Paired p d b (A+C) (B+D) := by
  refine ⟨pDvdRat_add u.1 v.1,?_⟩
  convert pDvdRat_add u.2 v.2 using 1
  ring

theorem paired_mul {p d a b : ℕ} {A B C D : ℚ} (u : Paired p d a A B) (v : Paired p d b C D) :
    Paired p d (a+b) (A*C) (B*D) := by
  have hD : pDvdRat p b D := by simpa using pDvdRat_add (pDvdRat_mono (by omega : b≤b+d) v.2) v.1
  refine ⟨pDvdRat_mul u.1 v.1,?_⟩
  have z := pDvdRat_mul u.2 hD
  rw [show a+d+b=a+b+d by omega] at z
  convert pDvdRat_add z (pDvdRat_mono (by omega : a+b+d≤a+(b+d)) (pDvdRat_mul u.1 v.2)) using 1
  ring

theorem paired_sum {ι : Type*} {S : Finset ι} {p d b : ℕ} {u v : ι → ℚ}
    (h : ∀ i ∈ S, Paired p d b (u i) (v i)) : Paired p d b (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  refine ⟨pDvdRat_sum (fun i hi => (h i hi).1),?_⟩
  rw [←sum_sub_distrib]
  exact pDvdRat_sum (fun i hi => (h i hi).2)

def traceValue (p a m h : ℕ) := dotProduct (orbit (p^a*h)) (orbit (p^a*(m-h)))

private theorem next_orbit {p : ℕ} [Fact p.Prime] (a h : ℕ) :
    (transfer p a h).mulVec (orbit (p^a*h))=(h+1:ℚ)^2 • orbit (p^a*(h+1)) := by
  simpa only [transfer,Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos a)] using normalized_orbit h (p^a-1)

private theorem trace_step {p : ℕ} [Fact p.Prime] (a m h : ℕ) (hh : h < m) :
    let j := m-(h+1)
    let B := normalized (-1-(h:ℚ)) (p^a-1)-transfer p a j
    ((h+1:ℕ):ℚ)^2*traceValue p a m (h+1)=
      (h:ℚ)^2*traceValue p a m h+
      (m:ℚ)*((m:ℚ)-2*h)*traceValue p a m h+
      dotProduct (orbit (p^a*h)) (B.mulVec (orbit (p^a*j))) := by
  intro j B
  have hj : m-h=j+1 := by dsimp [j]; omega
  have cm : (m:ℚ)=(j:ℚ)+1+h := by exact_mod_cast (show m=j+1+h by dsimp [j]; omega)
  let w := fun k => orbit (p^a*k)
  have trans : ((h:ℚ)+1)^2 * dotProduct (w (h+1)) (w j) =
      dotProduct (w h) ((normalized (-1-(h:ℚ)) (p^a-1)).mulVec (w j)) := by
    rw [←normalized_transpose (h:ℚ),dotProduct_mulVec,vecMul_transpose]
    change _=dotProduct ((transfer p a h).mulVec (w h)) (w j)
    rw [next_orbit,smul_dotProduct,smul_eq_mul]
  change ((h+1:ℕ):ℚ)^2 * dotProduct (w (h+1)) (w j)=_
  rw [Nat.cast_succ,trans]
  simp only [B,sub_mulVec,dotProduct_sub,next_orbit,dotProduct_smul,smul_eq_mul,traceValue,hj,cm,w]
  ring

/-- Both trace estimates in R1, including the common initial vector
at index zero. The parameter r may be any exponent with p^r ∣ m. -/
theorem trace_gain {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a r m h : ℕ) (hm : p^r ∣ m) (le : h ≤ m) :
    pDvdRat p r ((h:ℚ)^2*traceValue p a m h) ∧
    pDvdRat p (r+3*(a+1)) ((h:ℚ)^2*(traceValue p (a+1) m h-traceValue p a m h)) := by
  let d := 3*(a+1)
  have orbits (k : ℕ) (i : Fin 2) : Paired p d 0 (orbit (p^a*k) i) (orbit (p^(a+1)*k) i) := by
    refine ⟨?_,by simpa only [Nat.zero_add,d] using orbit_gain hp a k i⟩
    fin_cases i
    · exact pDvdRat_of_int_zero p (AperyReflection.BN (p^a*k):ℤ)
    · change pDvdRat p 0 (if p^a*k=0 then 0 else (AperyReflection.BN (p^a*k-1):ℚ))
      split_ifs
      · exact pDvdRat_zero ..
      · exact pDvdRat_of_int_zero p (AperyReflection.BN (p^a*k-1):ℤ)
  have pair (h : ℕ) (le : h ≤ m) : Paired p d r ((h:ℚ)^2*traceValue p a m h)
      ((h:ℚ)^2*traceValue p (a+1) m h) := by
    induction h with
    | zero => simp [Paired,pDvdRat_zero]
    | succ h ih =>
      let j := m-(h+1)
      let bracket := fun e => normalized (-1-(h:ℚ)) (p^e-1)-transfer p e j
      have hd : (p:ℤ)^r ∣ (-1-(h:ℤ))-(j:ℤ) := by
        have eq : m=j+(h+1) := by dsimp [j]; omega
        have castEq := congrArg (Nat.cast : ℕ → ℤ) eq
        push_cast at castEq
        rw [show -1-(h:ℤ)-j= -(m:ℤ) by linarith]
        exact dvd_neg.mpr (by exact_mod_cast hm)
      have br (i l : Fin 2) : Paired p d r (bracket a i l) (bracket (a+1) i l) := by
        have b := lipschitz hp a r (-1-(h:ℤ)) j hd i l
        have f := relative_lipschitz hp a r (-1-(h:ℤ)) j hd i l
        push_cast at b f
        refine ⟨b,?_⟩
        rw [Nat.add_comm] at f
        convert f using 1
        simp only [bracket,Matrix.sub_apply,transfer]
        ring
      have correction : Paired p d r
          (dotProduct (orbit (p^a*h)) ((bracket a).mulVec (orbit (p^a*j))))
          (dotProduct (orbit (p^(a+1)*h)) ((bracket (a+1)).mulVec (orbit (p^(a+1)*j)))) := by
        apply paired_sum
        intro i _
        have inner := paired_sum (S:=univ) (fun l _ => paired_mul (br i l) (orbits j l))
        simpa only [Nat.add_zero,Nat.zero_add,mulVec,dotProduct] using paired_mul (orbits h i) inner
      have factor : pDvdRat p r ((m:ℚ)*((m:ℚ)-2*h)) := by
        simpa using pDvdRat_mul (pDvdRat_of_int (m:ℤ) (by exact_mod_cast hm : (p:ℤ)^r ∣ (m:ℤ)))
          (pDvdRat_of_int_zero p ((m:ℤ)-2*h))
      have fix : Paired p d r ((m:ℚ)*((m:ℚ)-2*h)) ((m:ℚ)*((m:ℚ)-2*h)) :=
        ⟨factor,by simp [pDvdRat_zero]⟩
      have dot := paired_sum (S:=univ) (fun i _ => paired_mul (orbits h i) (orbits (m-h) i))
      rw [trace_step _ _ _ le,trace_step _ _ _ le]
      exact paired_add (paired_add (ih (by omega)) (by simpa only [Nat.add_zero,traceValue,dotProduct] using paired_mul fix dot)) correction
  have z := pair h le
  exact ⟨z.1,by simpa only [mul_sub] using z.2⟩

#print axioms trace_gain
end AperyTowerMatrix
