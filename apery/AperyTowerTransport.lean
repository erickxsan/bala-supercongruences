import AperyTowerGain

namespace AperyTowerTransport
open PowerSeries AperyDiagonal AperyExpTransport OeisA363986Part23
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

/-- The quadratic obstruction with the complete Cartier square retained. -/
noncomputable def obstruction (p : ℕ) (pn : p ≠ 0) (s : Bool) : ℚ⟦X⟧ :=
  (1-inputSeries s)*primitive p s + C (1/2:ℚ)*cart p (delta s p 1 pn ^ 2)

omit [Fact p.Prime] in
private theorem cart_scale (c : ℚ) (f : ℚ⟦X⟧) :
    cart p (C c*f)=C c*cart p f := by ext k; simp [cart,coeff_C_mul]

omit [Fact p.Prime] in
private theorem scale_delta (s : Bool) (M : ℕ) (pn : p≠0) :
    delta s p M pn = C (M:ℚ)*delta s p 1 pn := by
  ext k
  rw [coeff_C_mul]
  by_cases hk : p∣k
  · obtain ⟨j,rfl⟩ := hk
    rw [delta_on_multiples,delta_on_multiples]
    push_cast
    ring
  · rw [delta_on_units _ _ _ _ _ hk,delta_on_units _ _ _ _ _ hk]
    push_cast
    ring

omit [Fact p.Prime] in
private theorem cart_linear (s : Bool) (pn : p≠0) :
    cart p (delta s p 1 pn) = theta (primitive p s) := by
  ext k
  simp only [cart,coeff_mk,delta_split s 1 pn,map_add,coeff_C_mul,coeff_expand_mul,
    Nat.cast_one,map_one,one_mul,unitLog,dvd_mul_right,if_true,mul_zero,zero_add]

/-- Transport at full cubic precision for every multiple of p^a. -/
theorem cubic_transport (hp : 7≤p) (s : Bool) (M a : ℕ) (hm : p^a∣M) :
    let pn := (Fact.out : p.Prime).ne_zero
    pDvdRat p (3*(a+1)) (u s (p*M)-u s M -
      (M:ℚ)^2*coeff M (series s M*obstruction p pn s)) := by
  intro pn
  let D := delta s p 1 pn
  let A := series s M
  let d := delta s p M pn
  have fac : d = C (M:ℚ)*D := scale_delta s M pn
  have hu : bounded p 1 D := by
    rw [show D = _ from delta_split s 1 pn]
    apply bounded_add
    · simpa only [Nat.cast_one,mul_one,pow_one] using
        scale_series (AperyBernoulli.prime_power (p:=p) 1)
          (fun k => rep_integral (unitLog_rep s k))
    · intro k
      by_cases hk : p∣k
      · obtain ⟨j,rfl⟩ := hk
        simp only [Nat.cast_one,map_one,one_mul,coeff_expand_mul,coeff_theta]
        exact pDvdRat_mul (pDvdRat_of_int_zero p (j:ℤ))
          (pDvdRat_mono (show 1 ≤ 3+padicValNat p j by omega) (primitive_bound hp s j))
      · rw [coeff_expand_of_not_dvd _ _ _ hk]; exact pDvdRat_zero _ _
  have hm' := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast hm)
  have bd : bounded p (a+1) d := fac ▸ scale_series hm' hu
  have tail := exp_tail hp (by omega : 1≤a+1) d (by simp [d,delta,exponent]) bd
  have rem := on_expanded pn M A _ _ (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s))
    (fun j => tail (p*j))
  have lin : coeff (p*M) (expand p pn A*d) =
      (M:ℚ)^2*coeff M (A*((1-inputSeries s)*primitive p s)) := by
    rw [cart_product,fac,cart_scale,show cart p D = _ from cart_linear s pn,
      show A*(C (M:ℚ)*theta (primitive p s))=C (M:ℚ)*(A*theta (primitive p s)) by ring,
      coeff_C_mul,integrate_coefficient]
    ring
  have quad : coeff (p*M) (expand p pn A*(C (1/2:ℚ)*d^2)) =
      (M:ℚ)^2*coeff M (A*(C (1/2:ℚ)*cart p (D^2))) := by
    rw [cart_product,fac,mul_pow,← map_pow,cart_scale,cart_scale,
      show A*(C (1/2:ℚ)*(C ((M:ℚ)^2)*cart p (D^2))) =
        C ((M:ℚ)^2)*(A*(C (1/2:ℚ)*cart p (D^2))) by ring,coeff_C_mul]
  rw [diagonal_difference]
  change pDvdRat p _ (coeff _ (expand p pn A*(E d-1)) - _)
  convert rem using 1
  rw [show E d-(1+d+C (1/2:ℚ)*d^2)=(E d-1)-d-C (1/2:ℚ)*d^2 by ring]
  simp only [mul_sub,map_sub,lin,quad,obstruction,mul_add,map_add]
  dsimp only [A,D]
  ring

#print axioms cubic_transport
end AperyTowerTransport
