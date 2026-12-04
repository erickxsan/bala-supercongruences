import AperyTowerRelative
import Mathlib.Algebra.Polynomial.Div

namespace AperyTowerMatrix.Fractions
open Matrix Polynomial OeisA363986Part23 AperyBernoulli

noncomputable def evZ (x : ℤ) : ℤ[X] →+* ℚ :=
  (Int.castRingHom ℚ).comp (evalRingHom x)

private theorem regular_signed {p : ℕ} [Fact p.Prime] {q : ℤ[X]} (unit : UnitDen p q) (x : ℤ) :
    evZ x q ≠ 0 ∧ pDvdRat p 0 (evZ x q)⁻¹ := by
  have h := unit 1
  rw [pow_one] at h
  have u := h.map (evalRingHom (x:ZMod p))
  have eqn : ((q.eval x:ℤ):ZMod p)=(q.map (Int.castRingHom (ZMod p))).eval (x:ZMod p) := by
    exact (eval_map_apply (f:=Int.castRingHom (ZMod p)) (p:=q) x).symm
  have nz : ((q.eval x:ℤ):ZMod p) ≠ 0 := eqn ▸ u.ne_zero
  change ((q.eval x:ℤ):ℚ)≠0 ∧ pDvdRat p 0 (((q.eval x:ℤ):ℚ)⁻¹)
  cases hq : q.eval x with
  | ofNat n =>
    rw [hq] at nz
    change (((n:ℕ):ℤ):ZMod p) ≠ 0 at nz
    rw [Int.cast_natCast] at nz
    have c : ¬p ∣ n := fun h => nz ((ZMod.natCast_eq_zero_iff ..).mpr h)
    have pos : 0<n := Nat.pos_of_ne_zero (fun e => c (e ▸ dvd_zero _))
    change (((n:ℕ):ℤ):ℚ) ≠ 0 ∧ _
    simp only [Int.cast_natCast]
    exact ⟨by positivity,pDvdRat_inv_nat pos ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr c)⟩
  | negSucc n =>
    have sign : Int.negSucc n = -((n+1:ℕ):ℤ) := by omega
    rw [hq,sign,Int.cast_neg,Int.cast_natCast] at nz
    have c : ¬p ∣ n+1 := fun dvd => nz (neg_eq_zero.mpr ((ZMod.natCast_eq_zero_iff ..).mpr dvd))
    have v := pDvdRat_neg (pDvdRat_inv_nat (Nat.succ_pos n) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr c))
    rw [sign,Int.cast_neg,Int.cast_natCast,inv_neg]
    exact ⟨neg_ne_zero.mpr (by positivity),v⟩

private theorem nonzero_den (k : ℕ) (hk : 0<k) (x : ℤ) :
    factors ((k:ℚ)*x) (k-1) ≠ 0 := by
  have loop (j : ℕ) (hj : j<k) : factors ((k:ℚ)*x) j ≠ 0 := by
    induction j with
    | zero => simp [factors]
    | succ j ih =>
      rw [factors]
      apply mul_ne_zero _ (ih (by omega))
      have z : (k:ℤ)*x+j+1 ≠ 0 := by
        by_cases sign : 0≤x
        · positivity
        · have hx : x ≤ -1 := by omega
          nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0≤(k:ℤ)),
            (show ((j:ℤ)+1)<k by exact_mod_cast hj)]
      exact_mod_cast z
  exact loop _ (Nat.sub_lt hk (by decide))

private theorem cleared_signed (k : ℕ) (hk : 0<k) (x : ℤ) :
    evZ x (denominator k) • normalized (x:ℚ) (k-1)=(evZ x).mapMatrix (numerator k) := by
  have ex : evZ x X=(x:ℚ) := by simp [evZ]
  simp only [numerator,denominator,normalized,map_block,map_pow,map_mul,map_natCast,map_factors,ex]
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one,sub_add_cancel,smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by positivity) (nonzero_den k hk x))),one_smul]

/-- The same correction fraction represents the transfer difference at
all signed integer arguments, including the reflected negative indices. -/
theorem signed_descent {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ℕ) :
    ∃ q : ℤ[X], UnitDen p q ∧ ∃ P : M ℤ[X], ∀ x : ℤ, ∀ i j,
      normalized (x:ℚ) (p^(a+1)-1) i j - normalized (x:ℚ) (p^a-1) i j =
        (p:ℚ)^(3*(a+1))*((evZ x q)⁻¹*evZ x (P i j)) := by
  obtain ⟨q,unit,P,pol⟩ := relative_descent hp a
  refine ⟨q,unit,P,?_⟩
  intro x i j
  have clr (k : ℕ) (hk : 0<k) := congrArg (fun A : M ℚ => A i j) (cleared_signed k hk x)
  change ∀ k, 0<k → evZ x (denominator k)*normalized (x:ℚ) (k-1) i j=evZ x (numerator k i j) at clr
  have den (k : ℕ) (hk : 0<k) : evZ x (denominator k)≠0 := by
    have ex : evZ x X=(x:ℚ) := by simp [evZ]
    simp only [denominator,map_pow,map_mul,map_natCast,map_factors,ex]
    exact pow_ne_zero _ (mul_ne_zero (by positivity) (nonzero_den k hk x))
  have pp := (Fact.out : p.Prime).pos
  have eqn := congrArg (fun A : M ℤ[X] => evZ x (A i j)) pol
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,map_sub,map_mul,map_pow,map_natCast,
    ←clr _ (pow_pos pp a),←clr _ (pow_pos pp (a+1))] at eqn
  field_simp [(regular_signed unit x).1]
  apply mul_left_cancel₀ (mul_ne_zero (den _ (pow_pos pp a)) (den _ (pow_pos pp (a+1))))
  linear_combination (norm := ring) eqn

/-- The relative matrix difference gains the valuation of the distance
between the two arguments. This is the divided-difference bound in R1. -/
theorem relative_lipschitz {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a r : ℕ) (x y : ℤ)
    (hd : (p:ℤ)^r ∣ x-y) (i j : Fin 2) :
    pDvdRat p (3*(a+1)+r)
      ((normalized (x:ℚ) (p^(a+1)-1) i j-normalized (x:ℚ) (p^a-1) i j) -
       (normalized (y:ℚ) (p^(a+1)-1) i j-normalized (y:ℚ) (p^a-1) i j)) := by
  obtain ⟨q,unit,P,eqn⟩ := signed_descent hp a
  rw [eqn,eqn,←mul_sub]
  apply pDvdRat_mul (prime_power (p:=p) _)
  have diff (A : ℤ[X]) : pDvdRat p r (evZ x A-evZ y A) := by
    simpa only [evZ,RingHom.comp_apply,coe_evalRingHom,Int.coe_castRingHom,Int.cast_sub] using
      pDvdRat_of_int _ (dvd_trans hd (sub_dvd_eval_sub x y A))
  have qx := regular_signed unit x
  have qy := regular_signed unit y
  have integral (k : ℤ) (A : ℤ[X]) : pDvdRat p 0 (evZ k A) := pDvdRat_of_int_zero p _
  have num := pDvdRat_sub (pDvdRat_mul (diff (P i j)) (integral y q))
    (pDvdRat_mul (diff q) (integral y (P i j)))
  have h := pDvdRat_mul (pDvdRat_mul qx.2 qy.2) num
  simp only [Nat.zero_add,Nat.add_zero] at h
  convert h using 1
  field_simp [qx.1,qy.1]
  ring

theorem lipschitz {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a r : ℕ) (x y : ℤ)
    (hd : (p:ℤ)^r ∣ x-y) (i j : Fin 2) :
    pDvdRat p r (normalized (x:ℚ) (p^a-1) i j-normalized (y:ℚ) (p^a-1) i j) := by
  induction a with
  | zero =>
    have v := pDvdRat_of_int _ (dvd_trans hd (sub_dvd_eval_sub x y (AperyScaleSeven.step (X:ℤ[X]) i j)))
    fin_cases i <;> fin_cases j <;> simpa [normalized,factors,block,AperyScaleSeven.step] using v
  | succ a ih =>
    have h := relative_lipschitz hp a r x y hd i j
    convert pDvdRat_add ih (pDvdRat_mono (by omega : r ≤ 3*(a+1)+r) h) using 1
    ring

#print axioms signed_descent
#print axioms relative_lipschitz
#print axioms lipschitz
end AperyTowerMatrix.Fractions
