import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AperyCartier
open PowerSeries

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Multiply a coefficient with a partial divisibility gain by a coefficient
    of a high power. The cutoff D can be smaller than the height. -/
theorem term_gain {p : A} (hp : Prime p) (s D : ℕ) (i a z : A)
    (ha : p^s ∣ i*a)
    (hz : ∀ t ≤ s, p^t ∣ i → p^(min (t+1) D) ∣ z) :
    p^(min (s+1) D) ∣ a*z := by
  induction s generalizing a with
  | zero => exact dvd_mul_of_dvd_right (hz 0 le_rfl (by simp)) _
  | succ s ih =>
    by_cases h : p ∣ a
    · obtain ⟨b, rfl⟩ := h
      have hb : p^s ∣ i*b := by
        rw [pow_succ, mul_comm (p^s) p, mul_left_comm i p] at ha
        exact (mul_dvd_mul_iff_left hp.ne_zero).1 ha
      have h' := ih b hb (fun t ht => hz t (by omega))
      have hle : min (s+1+1) D ≤ min (s+1) D + 1 := by omega
      apply dvd_trans (pow_dvd_pow p hle)
      rw [pow_succ, mul_comm (p^_) p, mul_assoc]
      exact mul_dvd_mul_left p h'
    · exact dvd_mul_of_dvd_right
        (hz (s+1) le_rfl (hp.pow_dvd_of_dvd_mul_right _ h ha)) _

omit [IsDomain A] in
private theorem pow_coeff_dvd (E : PowerSeries A) (n j : ℕ) :
    (n : A) ∣ (j : A) * coeff j (E^n) := by
  cases j with
  | zero => simp
  | succ j =>
    use coeff j (E^(n-1) * derivative A E)
    have h := congrArg (coeff j) ((derivative A).leibniz_pow (a := E) n)
    rw [coeff_derivative, map_nsmul, smul_eq_mul, nsmul_eq_mul] at h
    simpa only [Nat.cast_succ, mul_comm] using h

/-- The coefficient estimate used after the Cartier block tests. -/
theorem coefficient_gain {p : A} (hp : Prime p) (s D m M : ℕ)
    (E Q : PowerSeries A) (hM : p^s ∣ (M : A))
    (hQ : ∀ k t : ℕ, t ≤ s → p^t ∣ (k : A) → p^(min (t+1) D) ∣ coeff k Q) :
    p^(min (s+1) D) ∣ coeff M (Q * E^(m*M)) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.dvd_sum
  intro k hk
  have hk' : k ≤ M := by simpa using hk
  let a := coeff (M-k) (E^(m*M))
  have h1 : p^s ∣ ((M-k : ℕ) : A) * a := by
    apply dvd_trans hM
    apply dvd_trans _ (pow_coeff_dvd E (m*M) (M-k))
    push_cast
    exact dvd_mul_left _ _
  have h2 : p^s ∣ (k : A)*a := by
    have h := dvd_sub (dvd_mul_of_dvd_left hM a) h1
    rw [Nat.cast_sub hk'] at h
    convert h using 1; ring
  change _ ∣ coeff k Q * a
  rw [mul_comm]
  exact term_gain hp s D (k : A) a _ h2 (hQ k)

#print axioms coefficient_gain
end AperyCartier

