import AperyTowerTransport

namespace AperyTowerPure
open PowerSeries Finset AperyDiagonal AperyExpTransport AperyTowerTransport OeisA363986Part23
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem series_digit (s : Bool) {M a i : ℕ} (hm : p^a∣M) (hi : i≠0)
    (hv : padicValNat p i ≤ a) :
    pDvdRat p (a-padicValNat p i) (coeff i (series s M)) := by
  have hM : pDvdRat p a (M:ℚ) := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast hm)
  have hint : bounded p 0 (inputSeries s) := by
    intro j
    by_cases hj : j=0
    · simp [inputSeries,hj,pDvdRat_zero]
    · simpa [inputSeries,hj] using pDvdRat_of_int_zero p (input s j:ℤ)
  have H := scale_series hM (product_bound hint (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s))) i
  have de := congrArg (coeff i) (theta_series s M)
  rw [coeff_theta,mul_assoc] at de
  rw [←de] at H
  have h := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.pos_of_ne_zero hi)
    (le_refl (padicValNat p i)) hv H
  have hn : (i:ℚ) ≠ 0 := by exact_mod_cast hi
  simpa [mul_div_cancel_left₀,hn] using h

private theorem interior_term (s : Bool) {M a i : ℕ} (hm : p^a∣M) (hi : i≠0)
    (f : ℚ⟦X⟧) (hf : ∀ b ≤ a, p^b ∣ M-i → pDvdRat p (b+3) (coeff (M-i) f)) :
    pDvdRat p (a+3) (coeff i (series s M)*coeff (M-i) f) := by
  let v := padicValNat p i
  by_cases h : a≤v
  · have d : p^a∣i := (padicValNat_dvd_iff_le hi).mpr h
    simpa only [zero_add] using pDvdRat_mul (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s) i)
      (hf a le_rfl (Nat.dvd_sub hm d))
  · have dvd : p^v∣i := (padicValNat_dvd_iff_le hi).mpr le_rfl
    have w : p^v∣M-i := Nat.dvd_sub (dvd_trans (pow_dvd_pow p (by omega : v≤a)) hm) dvd
    have bd := pDvdRat_mul (series_digit s hm hi (by omega : v≤a)) (hf v (by omega) w)
    rwa [show (a-v)+(v+3)=a+3 by omega] at bd

/-- At the pure power, all terms other than the top obstruction coefficient
disappear at cubic precision when the lower coefficients have their required digits. -/
theorem pure_coefficient (hp : 7≤p) (s : Bool) (a : ℕ)
    (hf : ∀ k < p^a, ∀ b ≤ a, p^b ∣ k →
      pDvdRat p (b+3) (coeff k (obstruction p (Fact.out : p.Prime).ne_zero s))) :
    let M := p^a
    let Q := obstruction p (Fact.out : p.Prime).ne_zero s
    pDvdRat p (3*(a+1)) (u s (p*M)-u s M-(M:ℚ)^2*coeff M Q) := by
  intro M Q
  have hm : p^a∣M := dvd_refl _
  have hM : 0<M := pow_pos (Fact.out : p.Prime).pos _
  have err : pDvdRat p (a+3) (coeff M (series s M*Q)-coeff M Q) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ']
    have c0 : coeff 0 (series s M)=1 := E_origin _ (by simp [exponent])
    rw [c0,Nat.sub_zero,one_mul,add_sub_cancel_right]
    apply pDvdRat_sum
    intro i hi
    have hh := mem_range.mp hi
    exact interior_term s hm (Nat.succ_ne_zero i) Q (hf _ (by dsimp only [M] at *; omega))
  have scaled := pDvdRat_mul (AperyBernoulli.prime_power (p:=p) (2*a)) err
  have t := cubic_transport hp s M a hm
  convert pDvdRat_add t (pDvdRat_mono (show 3*(a+1) ≤ 2*a+(a+3) by omega) scaled) using 1
  dsimp only [M,Q]
  push_cast
  rw [pow_mul]
  ring

/-- Coefficient bounds on the full obstruction suffice for the cubic
diagonal at arbitrary indices, including those with extra factors of p. -/
theorem diagonal_of_coefficients (hp : 7≤p) (s : Bool) (a n : ℕ)
    (hf : ∀ k ≤ n*p^a, ∀ b ≤ a, p^b ∣ k →
      pDvdRat p (b+3) (coeff k (obstruction p (Fact.out : p.Prime).ne_zero s))) :
    (p:ℤ)^(3*(a+1)) ∣ (u s (n*p^(a+1))).num-(u s (n*p^a)).num := by
  let M := n*p^a
  let Q := obstruction p (Fact.out : p.Prime).ne_zero s
  have hm : p^a∣M := dvd_mul_left _ _
  have bound : pDvdRat p (a+3) (coeff M (series s M*Q)) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply pDvdRat_sum
    intro i hi
    by_cases hz : i=0
    · subst i
      rw [Nat.sub_zero,show coeff 0 (series s M)=1 from E_origin _ (by simp [exponent]),one_mul]
      exact hf M le_rfl a le_rfl hm
    · exact interior_term s hm hz Q (hf _ (Nat.sub_le ..))
  have hM : pDvdRat p a (M:ℚ) := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast hm)
  have z := pDvdRat_mul (pDvdRat_pow hM 2) bound
  have bd := pDvdRat_add (cubic_transport hp s M a hm)
    (pDvdRat_mono (show 3*(a+1) ≤ 2*a+(a+3) by omega) z)
  rw [show n*p^(a+1)=p*M by dsimp [M]; rw [pow_succ]; ring]
  apply int_dvd_of_pDvdRat
  simpa only [Q,sub_add_cancel,Int.cast_sub,u_integer] using bd

#print axioms diagonal_of_coefficients
#print axioms series_digit
#print axioms pure_coefficient
end AperyTowerPure
