import AperyTowerSummation
import AperyTowerR14

namespace AperyTowerHarmonic
open Finset Polynomial AperyBernoulli AperyExpTransport OeisA363986Part23
open AperyTowerTriangular

variable {p : ℕ} [Fact p.Prime]

/-- Multiplication by the square of the low-scale argument removes the
loss from both harmonic denominators in the linear part of R13. -/
theorem weighted_first_prefix (hp : 7 ≤ p) (a l : ℕ) (hl : 0 < l) :
    let x := (p:ℚ)^a/l
    pDvdRat p (2*a+3) (x^2*(2*units p 1 (p*l))+(p:ℚ)^(2*a+1)*units p 2 p) := by
  intro x
  let b := padicValNat p l
  obtain ⟨j,hj⟩ := (pow_padicValNat_dvd (p:=p) (n:=l))
  have h := first_prefix hp b j
  have eqn : p^(b+1)*j=p*l := by rw [hj,pow_succ']; ring
  dsimp only at h
  rw [eqn] at h
  have lj : (l:ℚ)=(j:ℚ)*(p:ℚ)^b := by exact_mod_cast hj.trans (Nat.mul_comm ..)
  rw [mul_assoc (↑(p*l):ℚ),←lj] at h
  have v := pDvdRat_mul (prime_power (p:=p) (2*a)) h
  have div := pDvdRat_div_nat (Fact.out : p.Prime) (pow_pos hl 2)
    (show padicValNat p (l^2) ≤ 2*b by simp [b,padicValNat.pow])
    (show 2*b ≤ 2*a+(2*(b+1)+1) by omega) v
  have nz : (l:ℚ) ≠ 0 := by exact_mod_cast hl.ne'
  convert pDvdRat_mono (show 2*a+3 ≤ 2*a+(2*(b+1)+1)-2*b by omega) div using 1
  dsimp only [x]
  push_cast
  field_simp
  ring

private theorem scaled_first_integral (hp : 7 ≤ p) (a l : ℕ) (hl : 0 < l) :
    pDvdRat p (a+1) (((p:ℚ)^a/l)*units p 1 (p*l)) := by
  let b := padicValNat p l
  obtain ⟨j,hj⟩ := (pow_padicValNat_dvd (p:=p) (n:=l))
  have hd : p^(b+1) ∣ p*l := ⟨j,by rw [hj,pow_succ']; ring⟩
  have ref := reflect_prefix hp (p*l) (b+1) (by omega) hd
  have nbd : pDvdRat p (b+1) ((p*l:ℕ):ℚ) := pDvdRat_of_int ((p*l:ℕ):ℤ) (by exact_mod_cast hd)
  have sq := units_vanish (p:=p) 2 (p*l) (by decide) (by omega) (dvd_mul_right ..)
  have v := pDvdRat_sub (pDvdRat_mono (show b+1≤2*(b+1)+1 by omega) ref)
    (pDvdRat_mono (show b+1≤(b+1)+1 by omega) (pDvdRat_mul nbd sq))
  rw [add_sub_cancel_right] at v
  have half := pDvdRat_inv_nat (p:=p) (by decide : 0<2)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have w := pDvdRat_mul (prime_power (p:=p) a) (pDvdRat_mul half v)
  have div := pDvdRat_div_nat (Fact.out : p.Prime) hl (le_refl (padicValNat p l))
    (show b ≤ a+(0+(b+1)) by omega) w
  convert pDvdRat_mono (show a+1 ≤ a+(0+(b+1))-b by omega) div using 1
  push_cast
  ring

/-- Coefficientwise weighted unit-prefix correction at a multiple pl.
At l=t the multiplier x² equals one. This retains the exceptional
endpoint instead of treating it as a proper argument. -/
theorem weighted_linear_digit (hp : 7 ≤ p) (a l k : ℕ) (hl : 0 < l) (le : l ≤ p^a) :
    let x := (p:ℚ)^a/l
    let m := (p:ℚ)^(a+1)
    let z := (prefactorDigit hp a : ℚ)
    pDvdRat p (3*(a+1)+1) (x^2*(m^k*(unitPoly p (p*l)).coeff k-(if k=0 then 1 else 0)) -
      (if k=1 then z else if k=2 then z*x else 0)) := by
  intro x m z
  have nx : pDvdRat p 0 x := by
    rcases le.eq_or_lt with eq|lt
    · dsimp only [x]; rw [eq,Nat.cast_pow,div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
      exact pDvdRat_of_int_zero p 1
    · exact pDvdRat_mono (by decide : 0≤1) (proper_argument hl lt)
  have half := pDvdRat_inv_nat (p:=p) (by decide : 0<2)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  obtain ⟨e1,e2,e3⟩ := moments p (p*l)
  have base := prime_power (p:=p) (a+1)
  have nz : (l:ℚ)≠0 := by exact_mod_cast hl.ne'
  by_cases high : 4 ≤ k
  · have h := pDvdRat_mul (pDvdRat_pow nx 2)
      (pDvdRat_mul (pDvdRat_pow base k) (coeff_integral (p:=p) (p*l) k))
    have exp : 3*(a+1)+1 ≤ 2*0+(k*(a+1)+0) := by nlinarith [Nat.mul_le_mul_right (a+1) high]
    simpa [show k≠0 by omega,show k≠1 by omega,show k≠2 by omega,m] using pDvdRat_mono exp h
  have low : k≤3 := by omega
  interval_cases k
  · have c0 : (unitPoly p (p*l)).coeff 0=1 := by simp [unitPoly,Polynomial.coeff_zero_eq_eval_zero,eval_prod]
    simp [c0,pDvdRat_zero]
  · have h := pDvdRat_mul half (pDvdRat_mul base (weighted_first_prefix hp a l hl))
    convert pDvdRat_mono (show 3*(a+1)+1 ≤ 0+(a+1+(2*a+3)) by omega) h using 1
    simp only [e1]
    norm_num [x,m,z,prefactorDigit]
    ring
  · have h := pDvdRat_sub (pDvdRat_mono (show a+2 ≤ 2*(a+1) by omega)
      (pDvdRat_pow (scaled_first_integral hp a l hl) 2))
      (pDvdRat_mono (show a+2 ≤ 0+(a+2) by omega) (pDvdRat_mul nx (weighted_square_prefix hp a l hl)))
    have b := pDvdRat_mul half (pDvdRat_mul (pDvdRat_pow base 2) h)
    convert pDvdRat_mono (show 3*(a+1)+1 ≤ 0+(2*(a+1)+(a+2)) by omega) b using 1
    rw [show (unitPoly p (p*l)).coeff 2=((units p 1 (p*l))^2-units p 2 (p*l))/2 by linarith]
    norm_num [x,m,z,prefactorDigit,-mul_eq_zero]
    field_simp [nz]
    ring
  · have S (k : ℕ) (hk : 0<k) (lt : k<p-1) := units_vanish (p:=p) k (p*l) hk lt (dvd_mul_right ..)
    have h := pDvdRat_add (pDvdRat_sub (pDvdRat_mono (by decide : 1 ≤ 3*1)
      (pDvdRat_pow (S 1 (by decide) (by omega)) 3))
      (pDvdRat_mono (by decide : 1 ≤ 0+1+1) (pDvdRat_mul
        (pDvdRat_mul (pDvdRat_of_int_zero p 3) (S 1 (by decide) (by omega)))
        (S 2 (by decide) (by omega))))) (pDvdRat_mul (pDvdRat_of_int_zero p 2) (S 3 (by decide) (by omega)))
    have sixth := pDvdRat_inv_nat (p:=p) (by decide : 0<6)
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
    have b := pDvdRat_mul (pDvdRat_pow nx 2) (pDvdRat_mul (pDvdRat_pow base 3) (pDvdRat_mul sixth h))
    convert pDvdRat_mono (show 3*(a+1)+1 ≤ 2*0+(3*(a+1)+(0+1)) by omega) b using 1
    rw [show (unitPoly p (p*l)).coeff 3=((units p 1 (p*l))^3-3*units p 1 (p*l)*units p 2 (p*l)+2*units p 3 (p*l))/6 by linarith]
    norm_num [m,-mul_eq_zero]
    ring_nf
    simp

#print axioms weighted_linear_digit
end AperyTowerHarmonic
