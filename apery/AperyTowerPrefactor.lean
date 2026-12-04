import AperyTowerHarmonic

namespace AperyTowerHarmonic
open Finset Polynomial AperyBernoulli AperyExpTransport OeisA363986Part23

/-- Unscaled unit factors. Evaluation at m times a parameter gives the
extra prefactor of one linear factor on passing from m/p to m. -/
noncomputable def unitPoly (p N : ℕ) : ℚ[X] :=
  ∏ i ∈ range N, (1+C (term p 1 i)*X)

private theorem unitPoly_step (p n k : ℕ) :
    (unitPoly p (n+1)).coeff (k+1) = (unitPoly p n).coeff (k+1) +
      term p 1 n * (unitPoly p n).coeff k := by
  simp only [unitPoly,prod_range_succ,mul_add,mul_one,←mul_assoc,coeff_add,coeff_mul_X,coeff_mul_C]
  ring

private theorem unitPoly_origin (p n : ℕ) : (unitPoly p n).coeff 0=1 := by
  induction n with
  | zero => simp [unitPoly]
  | succ n ih => simpa [unitPoly,prod_range_succ,mul_add,←mul_assoc] using ih

theorem moments (p n : ℕ) :
    let A := unitPoly p n
    let S := fun k => units p k n
    A.coeff 1=S 1 ∧ 2*A.coeff 2=(S 1)^2-S 2 ∧
      6*A.coeff 3=(S 1)^3-3*S 1*S 2+2*S 3 := by
  dsimp only
  induction n with
  | zero => simp [unitPoly,units,coeff_one]
  | succ n ih =>
    have u (k : ℕ) (hk : k≠0) : units p k (n+1)=units p k n+(term p 1 n)^k := by
      simp only [units,sum_range_succ,term,pow_one]
      split_ifs <;> simp_all
    rw [u 1 (by decide),u 2 (by decide),u 3 (by decide)]
    obtain ⟨h1,h2,h3⟩ := ih
    constructor
    · rw [show 1=0+1 by rfl,unitPoly_step,unitPoly_origin,mul_one,h1,pow_one]
    constructor
    · rw [show 2=1+1 by rfl,unitPoly_step,h1,pow_one]
      linear_combination h2
    · rw [show 3=2+1 by rfl,unitPoly_step,pow_one]
      linear_combination h3 + 3*term p 1 n*h2

variable {p : ℕ} [Fact p.Prime]

private theorem weight_integral (n : ℕ) : pDvdRat p 0 (term p 1 n) := by
  by_cases h : p∣n
  · simp [term,h,pDvdRat_zero]
  · simpa [term,h] using rep_integral (rep_inv n h)

theorem coeff_integral (n k : ℕ) : pDvdRat p 0 ((unitPoly p n).coeff k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [unitPoly,coeff_one,pDvdRat_zero]
    exact pDvdRat_of_int_zero p 1
  | succ n ih =>
    cases k with
    | zero => rw [unitPoly_origin]; exact pDvdRat_of_int_zero p 1
    | succ k =>
      rw [unitPoly_step]
      exact pDvdRat_add (ih _) (pDvdRat_mul (weight_integral n) (ih k))

/-- R14 for a unit product of linear factors, as a coefficientwise
congruence before specializing the parameter. The linear and quadratic
coefficients have the same cubic digit and all higher digits vanish. -/
theorem linear_prefactor_digit (hp : 7 ≤ p) (a k : ℕ) :
    let m := p^(a+1)
    let C₀ := (p:ℚ)^(2*(a+1)+a)*units p 2 p
    pDvdRat p (3*(a+1)+1) ((m:ℚ)^k*(unitPoly p m).coeff k -
      (if k=0 then 1 else if k=1 ∨ k=2 then -C₀/2 else 0)) := by
  intro m C₀
  have pwr := prime_power (p:=p)
  have h2 := unit_square_scale hp a
  have h1 := first_prefix hp a 1
  simp only [Nat.cast_one,mul_one] at h1
  have hn : p ∣ m := by dsimp [m]; rw [pow_succ']; exact dvd_mul_right ..
  have z1 := units_vanish (p:=p) 1 m (by decide) (by omega) hn
  have z2 := units_vanish (p:=p) 2 m (by decide) (by omega) hn
  have z3 := units_vanish (p:=p) 3 m (by decide) (by omega) hn
  have den (d : ℕ) (hd : 0<d) (lt : d<p) := pDvdRat_inv_nat hd
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd lt))
  have half := den 2 (by decide) (by omega)
  have sixth := den 6 (by decide) (by omega)
  obtain ⟨eq1,eq2,eq3⟩ := moments p m
  have U : pDvdRat p (a+1) (units p 1 m) := by
    have refl := reflect_prefix hp m (a+1) (by omega) (dvd_refl _)
    have v := pDvdRat_mul (pwr (a+1)) (pDvdRat_mono (by decide : 0≤1) z2)
    rw [←Nat.cast_pow] at v
    have b := pDvdRat_mul half (pDvdRat_sub (pDvdRat_mono (by omega : a+1 ≤ 2*(a+1)+1) refl)
      (pDvdRat_mono (by omega : a+1 ≤ a+1+0) v))
    rw [zero_add] at b
    convert b using 1
    dsimp only [m]
    push_cast
    ring
  by_cases high : 4 ≤ k
  · have b := pDvdRat_mul (pwr ((a+1)*k)) (coeff_integral (p:=p) m k)
    have le : 3*(a+1)+1 ≤ (a+1)*k+0 := by nlinarith [Nat.mul_le_mul_left (a+1) high]
    simp only [if_neg (by omega : k≠0),if_neg (by omega : ¬(k=1 ∨ k=2)),sub_zero]
    simpa [m,pow_mul] using pDvdRat_mono le b
  have low : k ≤ 3 := by omega
  interval_cases k
  · simp [unitPoly_origin,pDvdRat_zero]
  · have b := pDvdRat_mul half (pDvdRat_mul (pwr (a+1)) h1)
    convert pDvdRat_mono (show 3*(a+1)+1 ≤ 0+(a+1+(2*(a+1)+1)) by omega) b using 1
    simp only [eq1]
    simp [m,C₀,pow_add,pow_mul]
    ring
  · have u2 := pDvdRat_pow U 2
    have d := pDvdRat_sub (pDvdRat_mono (by omega : a+2 ≤ 2*(a+1)) u2) h2
    have b := pDvdRat_mul half (pDvdRat_mul (pwr (2*(a+1))) d)
    convert pDvdRat_mono (show 3*(a+1)+1 ≤ 0+(2*(a+1)+(a+2)) by omega) b using 1
    norm_num
    dsimp only [C₀,m] at *
    push_cast
    rw [pow_add (p:ℚ) (2*(a+1)) a,show (p:ℚ)^(2*(a+1))=((p:ℚ)^(a+1))^2 by ring]
    linear_combination ((p:ℚ)^(a+1))^2/2*eq2
  · have prod := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p 3) z1) z2
    have main := pDvdRat_add (pDvdRat_sub (pDvdRat_mono (by decide : 1 ≤ 3*1) (pDvdRat_pow z1 3))
      (pDvdRat_mono (by decide : 1 ≤ 0+1+1) prod)) (pDvdRat_mul (pDvdRat_of_int_zero p 2) z3)
    have b := pDvdRat_mul (pwr (3*(a+1))) (pDvdRat_mul sixth main)
    convert b using 1
    norm_num
    dsimp only [m] at *
    push_cast
    rw [show (p:ℚ)^(3*(a+1))=((p:ℚ)^(a+1))^3 by ring]
    linear_combination ((p:ℚ)^(a+1))^3/6*eq3

#print axioms linear_prefactor_digit
end AperyTowerHarmonic
