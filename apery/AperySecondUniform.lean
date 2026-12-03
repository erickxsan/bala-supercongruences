import AperySecondCriterion

namespace AperyDiagonal
open PowerSeries AperyExpTransport OeisA363986Part23
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

private theorem integer_witness {s : Bool} {N M r : ℕ} (h : pDvdRat p r (u s N-u s M)) :
    ∃ z : ℤ, u s N-u s M=(p:ℚ)^r*z := by
  have e : pDvdRat p r (((u s N).num-(u s M).num:ℤ):ℚ) := by
    rw [Int.cast_sub,u_integer,u_integer]; exact h
  obtain ⟨z,hz⟩ := int_dvd_of_pDvdRat e
  refine ⟨z,?_⟩
  rw [← u_integer s N,← u_integer s M,← Int.cast_sub,hz]
  push_cast
  rfl

theorem first_extra_integer (hp : 7≤p) (s : Bool) (n a : ℕ) :
    ∃ z : ℤ, u s (n*p^(a+1))-u s (n*p^a)=(p:ℚ)^(2*a+3)*z := by
  apply integer_witness
  rw [show n*p^(a+1)=p*(n*p^a) by rw [pow_succ]; ring]
  exact first_extra_digit hp s _ a (dvd_mul_left _ _)

theorem height_two_five (hp : 7≤p) (s : Bool) (n : ℕ) :
    ∃ z : ℤ, u s (n*p^2)-u s (n*p)=(p:ℚ)^5*z := by
  simpa only [pow_one] using first_extra_integer hp s n 1

private theorem prime_series_unit (s : Bool) (M i : ℕ) (hm : p∣M) (hi : ¬p∣i) :
    pDvdRat p 1 (coeff i (series s M)) := by
  let I := integral_at_prime (p:=p) s M (AperyGauss.gauss_input s)
  have hM : pDvdRat p 1 (M:ℚ) := pDvdRat_of_int (M:ℤ) (by simpa only [pow_one] using (show (p:ℤ)∣(M:ℤ) by exact_mod_cast hm))
  have hi' : i≠0 := fun e => hi (e ▸ dvd_zero _)
  have hint : bounded p 0 (inputSeries s) := by
    intro j
    by_cases hj : j=0
    · simp [inputSeries,hj,pDvdRat_zero]
    · simpa [inputSeries,hj] using pDvdRat_of_int_zero p (input s j:ℤ)
  have h := scale_series hM (product_bound hint I) i
  have e := congrArg (coeff i) (theta_series s M)
  rw [coeff_theta,mul_assoc] at e
  rw [←e] at h
  have inv := pDvdRat_inv_nat (Nat.pos_of_ne_zero hi') ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hi)
  have hh := pDvdRat_mul inv h
  have neq : (i:ℚ)≠0 := by exact_mod_cast hi'
  simpa [← mul_assoc,neq] using hh

/-- One additional digit at the multiples of p suffices at every height above the first. -/
theorem height_two_of_obstruction (hp : 7≤p) (s : Bool)
    (lift : ∀ j, pDvdRat p 4 (coeff (p*j) (obstruction2 p s))) (n : ℕ) :
    ∃ z : ℤ, u s (n*p^2)-u s (n*p)=(p:ℚ)^6*z := by
  let M := n*p
  have hM : p∣M := dvd_mul_left _ _
  have hh := quadratic_transport hp s M 1 (by simpa using hM)
  let A := series s M
  let Q := obstruction2 p s
  have special : pDvdRat p 4 (coeff M (A*Q)) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply pDvdRat_sum
    intro i hi
    have hi' : i≤M := by have := Finset.mem_range.mp hi; omega
    by_cases h : p∣M-i
    · obtain ⟨j,e⟩ := h
      rw [e]
      exact pDvdRat_mul (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s) i) (lift j)
    · have hu : ¬p∣i := fun h' => h (Nat.dvd_sub hM h')
      exact pDvdRat_mul (prime_series_unit s M i hM hu) (obstruction2_bound hp s (M-i))
  have m1 := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^1∣(M:ℤ) by rw [pow_one]; exact_mod_cast hM)
  have prod := pDvdRat_mul (pDvdRat_pow m1 2) special
  have h6 := pDvdRat_add hh prod
  apply integer_witness
  rw [show n*p^2=p*M by dsimp [M]; ring]
  simpa [A,Q] using h6

#print axioms first_extra_integer
#print axioms height_two_five
#print axioms height_two_of_obstruction
end AperyDiagonal

