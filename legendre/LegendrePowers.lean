import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic

/-! Integer-exponent Newton expansion for shifted Legendre coefficients.
The tail estimate works for arbitrary primes at least five. The final
theorems evaluate the actual coefficients at the indicated small indices. -/
namespace LegendrePowers

open Finset

def h (n j : ℕ) : ℤ := (n.choose j : ℤ) * ((n+j).choose j : ℤ)

/-- Coefficient of degree j in (H_n - 1)^r. -/
def coeff (n : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | r+1, j => ∑ i ∈ range j, h n (i+1) * coeff n r (j-1-i)

def moment (n r : ℕ) : ℤ :=
  ∑ j ∈ range (n+1), (n.choose j : ℤ) * coeff n r j

noncomputable def B (n : ℕ) (t : ℤ) : ℤ :=
  ∑ r ∈ range (n+1), Ring.choose t r * moment n r

theorem binomial_mul_index (t : ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℤ) * Ring.choose t r = t * Ring.choose (t-1) (r-1) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose t (k := 1) hr

theorem newton_term {p r e : ℕ} [Fact p.Prime] {t m : ℤ} (hr : 0 < r)
    (budget : padicValNat p r + 3 ≤ e) (hm : (p : ℤ)^e ∣ m) :
    (p : ℤ)^(3 + padicValInt p t) ∣ Ring.choose t r * m := by
  by_cases hc : Ring.choose t r = 0
  · simp [hc]
  by_cases hz : m = 0
  · simp [hz]
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  have eqn := binomial_mul_index t hr
  have hn : t * Ring.choose (t-1) (r-1) ≠ 0 := eqn ▸ mul_ne_zero hr' hc
  obtain ⟨ht, hb⟩ := mul_ne_zero_iff.mp hn
  have v := congrArg (padicValInt p) eqn
  rw [padicValInt.mul hr' hc, padicValInt.mul ht hb, padicValInt.of_nat] at v
  have vm := ((padicValInt_dvd_iff e m).mp hm).resolve_left hz
  apply (padicValInt_dvd_iff _ _).mpr
  right
  rw [padicValInt.mul hc hz]
  omega

theorem tail_term {p r : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hr : 3 ≤ r)
    (t m : ℤ) (hm : (p : ℤ)^r ∣ m) :
    (p : ℤ)^(3 + padicValInt p t) ∣ Ring.choose t r * m := by
  apply newton_term (by omega : 0 < r) _ hm
  rcases lt_trichotomy r p with hlt | heq | hgt
  · have hnd : ¬p ∣ r := fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hlt
    rw [padicValNat.eq_zero_of_not_dvd hnd]
    omega
  · subst r
    rw [padicValNat_self]
    omega
  · have hh := padicValNat_add_le_self hgt
    omega

theorem B_one (t : ℤ) : B 1 t = 1 + 2*t := by
  have h0 : moment 1 0 = 1 := by decide
  have h1 : moment 1 1 = 2 := by decide
  simp [B, sum_range_succ, h0, h1]
  ring

theorem B_two (t : ℤ) : B 2 t = 1 + 18*t*t := by
  have h0 : moment 2 0 = 1 := by decide
  have h1 : moment 2 1 = 18 := by decide
  have h2 : moment 2 2 = 36 := by decide
  have hh := binomial_mul_index t (r := 2) (by decide)
  norm_num at hh
  simp [B, sum_range_succ, h0, h1, h2]
  linarith

theorem ternary_base (t : ℤ) (ht : 3 ∣ t) :
    (3 : ℤ)^(3 + padicValInt 3 t) ∣ B 2 t - 1 := by
  obtain ⟨a, ha⟩ := ht
  obtain ⟨b, hb⟩ := padicValInt_dvd (p := 3) t
  use 2*a*b
  rw [B_two, pow_add]
  linear_combination 18*t*ha + 54*a*hb

theorem A364116_counterexample : B 3 3 = 5623 := by
  have b (r : ℕ) : Ring.choose (3 : ℤ) r = ((3 : ℕ).choose r : ℤ) :=
    Ring.choose_natCast 3 r
  simp only [B, b]
  decide

/-- The two moment congruences and the elementary divisibility of higher
moments suffice for every signed exponent at once. -/
theorem of_moments {p n : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (hn : 2 ≤ n)
    (c t : ℤ) (h0 : moment n 0 = 1)
    (h1 : (p : ℤ)^3 ∣ moment n 1 - c) (h2 : (p : ℤ)^3 ∣ moment n 2)
    (hh : ∀ r, 3 ≤ r → r ≤ n → (p : ℤ)^r ∣ moment n r) :
    (p : ℤ)^(3 + padicValInt p t) ∣ B n t - (1+c*t) := by
  let M := (p : ℤ)^(3 + padicValInt p t)
  have a : M ∣ t*(moment n 1 - c) := by
    simpa [M] using newton_term (p := p) (r := 1) (e := 3) (t := t)
      (by decide) (by simp) h1
  have hnd : ¬p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have b : M ∣ Ring.choose t 2 * moment n 2 :=
    newton_term (by decide) (by simp [padicValNat.eq_zero_of_not_dvd hnd]) h2
  have partialSum (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ n) :
      M ∣ (∑ r ∈ range (j+1), Ring.choose t r * moment n r) - (1+c*t) := by
    induction j, lo using Nat.le_induction with
    | base =>
      simpa [sum_range_succ, h0, mul_sub, mul_add, mul_neg, mul_comm c t, sub_eq_add_neg,
        add_comm, add_left_comm, add_assoc] using dvd_add a b
    | succ j hj ih =>
      rw [sum_range_succ, add_sub_right_comm]
      exact dvd_add (ih (by omega)) (tail_term hp (by omega) _ _ (hh _ (by omega) hi))
  exact partialSum n hn le_rfl

/-- At p=5, k=1 these two indices comprise all three congruences. -/
theorem quinary_base (t : ℤ) :
    (5 : ℤ)^(3 + padicValInt 5 t) ∣ B 5 t - (1+2*t) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply of_moments (by decide) (by decide) <;> try decide

theorem quinary_shift (t : ℤ) :
    (5 : ℤ)^(3 + padicValInt 5 t) ∣ B 4 t - 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using of_moments (p := 5) (n := 4) (by decide) (by decide) 0 t
    (by decide) (by decide) (by decide) (by intro r lo hi; interval_cases r <;> decide)

end LegendrePowers
