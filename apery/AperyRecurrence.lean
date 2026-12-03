import AperyInputs

namespace AperyRecurrence
open AperyInputs

private def f (n j : ℕ) : ℚ := (n.choose j : ℚ)^2 * (n+j).choose j

private theorem raiseN (n j : ℕ) :
    (n+1-j : ℚ)^2 * f (n+1) j = (n+1 : ℚ) * (n+j+1 : ℚ) * f n j := by
  by_cases h : j ≤ n+1
  · have a := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n j)
    have b := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (n+j) j)
    rw [show n+j+1-j=n+1 by omega] at b
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at a b
    dsimp [f]
    rw [Nat.add_right_comm n 1 j]
    linear_combination
      -(((n+1).choose j : ℚ)*(n+1-j) + (n.choose j : ℚ)*(n+1)) *
        ((n+j+1).choose j : ℚ) * a - (n.choose j : ℚ)^2*(n+1)*b
  · simp [f, Nat.choose_eq_zero_of_lt (show n+1<j by omega),
      Nat.choose_eq_zero_of_lt (show n<j by omega)]

private theorem raiseK (n j : ℕ) :
    (j+1 : ℚ)^3 * f n (j+1) = (n-j : ℚ)^2*(n+j+1 : ℚ)*f n j := by
  by_cases h : j ≤ n
  · have a := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n j)
    have b := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (n+j) j)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at a b
    dsimp [f]
    rw [← Nat.add_assoc n j 1]
    linear_combination
      (((n.choose (j+1) : ℚ))*(j+1) + (n.choose j : ℚ)*(n-j)) *
        ((n+j+1).choose (j+1) : ℚ)*(j+1)*a - (n.choose j : ℚ)^2*(n-j)^2*b
  · simp [f, Nat.choose_eq_zero_of_lt (show n<j by omega),
      Nat.choose_eq_zero_of_lt (show n<j+1 by omega)]

private def P (n j : ℚ) := j^2 + (6*n+1)*j - 11*n^2 - 15*n - 4

private def primitive (n j : ℕ) :=
  (j:ℚ)^3 * P n j * f (n+1) j / ((n+1 : ℚ)*(n+j+1 : ℚ)*(n+j : ℚ))

private theorem difference (m j : ℕ) :
    (m+2 : ℚ)^2*f (m+2) j - (11*(m+1 : ℚ)*(m+2)+3)*f (m+1) j -
      (m+1 : ℚ)^2*f m j = primitive (m+1) (j+1) - primitive (m+1) j := by
  have a := raiseN m j
  have b := raiseN (m+1) j
  have c := raiseK (m+2) j
  push_cast at a b c
  have A : f m j = (m+1-j : ℚ)^2*f (m+1) j / ((m+1 : ℚ)*(m+j+1)) := (eq_div_iff (show ((m+1 : ℚ)*(m+j+1)) ≠ 0 by positivity)).2
    (by linear_combination -a)
  have B : f (m+1) j = (m+1+1-j : ℚ)^2*f (m+2) j / ((m+1+1 : ℚ)*(m+1+j+1)) := (eq_div_iff
      (show (((m:ℚ)+1+1)*(m+1+j+1)) ≠ 0 by positivity)).2
    (by linear_combination -b)
  have C : f (m+2) (j+1) = (m+2-j : ℚ)^2*(m+2+j+1 : ℚ)*f (m+2) j / (j+1 : ℚ)^3 := (eq_div_iff (show (j+1 : ℚ)^3 ≠ 0 by positivity)).2
    (by linear_combination c)
  unfold primitive P
  rw [C,A,B]
  push_cast
  field_simp
  ring

theorem recurrence (m : ℕ) :
    (m+2 : ℚ)^2*B (m+2) =
      (11*(m+1 : ℚ)*(m+2)+3)*B (m+1) + (m+1 : ℚ)^2*B m := by
  have h := Finset.sum_congr (s₁ := Finset.range (m+3)) rfl (fun j _ => difference m j)
  rw [Finset.sum_range_sub] at h
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  have hzero : primitive (m+1) (m+3) = 0 := by simp [primitive, f]
  rw [hzero, show primitive (m+1) 0 = 0 by simp [primitive], sub_zero] at h
  have h0 : ∑ j ∈ Finset.range (m+3), f m j = B m := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [f, B, Nat.choose_eq_zero_of_lt (show m < m + 2 by omega)]
  have h1 : ∑ j ∈ Finset.range (m+3), f (m+1) j = B (m+1) := by
    rw [Finset.sum_range_succ]
    simp [f,B]
  rw [h0,h1] at h
  change _ * B (m+2) - _ * B (m+1) - _ * B m = 0 at h
  linarith

#print axioms recurrence
end AperyRecurrence

