import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AperyDiagonal

open PowerSeries
open scoped PowerSeries

def input (plus : Bool) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k+1), k.choose j * (k-1).choose j *
    (if plus then k+j-1 else k+j).choose j

noncomputable def exponent (plus : Bool) (n : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (n : ℚ) * input plus k / k

noncomputable def series (plus : Bool) (n : ℕ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst (exponent plus n)

noncomputable def u (plus : Bool) (n : ℕ) : ℚ := coeff n (series plus n)

private theorem cc (p : Bool) (n : ℕ) : (exponent p n).constantCoeff = 0 := by
  simp [exponent]

private theorem substOK (p : Bool) (n : ℕ) : HasSubst (exponent p n) :=
  .of_constantCoeff_zero (cc p n)

theorem origin (p : Bool) (n : ℕ) : coeff 0 (series p n) = 1 := by
  rw [series, coeff_subst' (substOK p n), finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro i hi
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, cc, zero_pow hi, smul_zero]

theorem recurrence (p : Bool) (n k : ℕ) :
    coeff (k+1) (series p n) * (k+1 : ℚ) =
    ∑ i ∈ Finset.range (k+1), (n : ℚ) * input p (i+1) * coeff (k-i) (series p n) := by
  have h : derivative ℚ (series p n) = derivative ℚ (exponent p n) * series p n := by
    rw [series, derivative_subst (substOK p n), derivative_exp, mul_comm]
  have h' := congrArg (coeff k) h
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h'
  rw [h']
  apply Finset.sum_congr rfl
  intro i hi
  rw [coeff_derivative, exponent, coeff_mk]
  push_cast
  field_simp

/-- An integer table checked against the finite differential recurrence certifies
    an actual rational formal-series coefficient. -/
theorem table (p : Bool) (n : ℕ) (a : ℕ → ℕ) (h0 : a 0 = 1)
    (rows : ∀ k : Fin n, a (k.val+1) * (k.val+1) =
      ∑ i ∈ Finset.range (k.val+1), n * input p (i+1) * a (k.val-i)) :
    u p n = (a n : ℚ) := by
  have h : ∀ k ≤ n, coeff k (series p n) = (a k : ℚ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      cases k with
      | zero => simp [origin, h0]
      | succ k =>
        apply mul_right_cancel₀ (show (k+1 : ℚ) ≠ 0 by positivity)
        rw [recurrence]
        have hr := rows ⟨k, by omega⟩
        push_cast at *
        calc
          _ = ∑ i ∈ Finset.range (k+1), (n : ℚ) * input p (i+1) * (a (k-i) : ℚ) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [ih (k-i) (by omega) (by omega)]
          _ = _ := by exact_mod_cast hr.symm
  exact h n le_rfl

#print axioms table
end AperyDiagonal

