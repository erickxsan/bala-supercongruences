import AperyDiagonal

namespace AperyInputs
open AperyDiagonal

private def C (n j : ℕ) : ℚ := n.choose j

def B (n : ℕ) : ℚ := ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ)^2 * (n+j).choose j

private def w (n j : ℕ) : ℚ := (j : ℚ)^3 * C (n+1) j ^ 2 * C (n+j) j

private theorem row (n j : ℕ) (hj : j ≤ n+1) (p : Bool) :
    ((n:ℚ)+1)^3 *
      (5 * (C (n+1) j * C n j * (if p then C (n+j) j else C (n+j+1) j)) -
        (if p then 1 else 2) * (C (n+1) j ^ 2 * C (n+j+1) j) -
        (if p then 2 else -1) * (C n j ^ 2 * C (n+j) j)) =
      (if p then 2 else 4) * (w n (j+1) - w n j) := by
  let K : ℚ := n+1
  let J : ℚ := j
  have hK : K ≠ 0 := by dsimp [K]; positivity
  have hJ : J+1 ≠ 0 := by dsimp [J]; positivity
  have hb : C n j * K = C (n+1) j * (K-J) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq n j)
    simpa [C, K, J, Nat.cast_sub hj] using h
  have hu : C (n+j) j * (K+J) = C (n+j+1) j * K := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_mul_succ_eq (n+j) j)
    rw [show n+j+1-j = n+1 by omega] at h
    simpa [C, K, J, add_right_comm] using h
  have ha : C (n+1) (j+1) * (J+1) = C (n+1) j * (K-J) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (n+1) j)
    simpa [C,K,J,Nat.cast_sub hj] using h
  have hd : (K+J) * C (n+j) j = C (n+j+1) (j+1) * (J+1) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (n+j) j)
    simpa [C,K,J,add_right_comm] using h
  change K^3 * _ = _
  unfold w
  rw [← Nat.add_assoc n j 1]
  push_cast
  change K^3 * _ = (if p then 2 else 4) * ((J+1)^3 * _ * _ - J^3 * _ * _)
  rw [(eq_div_iff hK).2 hb, (eq_div_iff hK).2 hu.symm, (eq_div_iff hJ).2 ha, (eq_div_iff hJ).2 hd.symm]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp <;> ring

theorem linear_input (n : ℕ) (p : Bool) :
    5 * (input p (n+1) : ℚ) =
      (if p then 1 else 2) * B (n+1) + (if p then 2 else -1) * B n := by
  have rows := Finset.sum_congr (s₁ := Finset.range (n+1+1)) rfl
    (fun j hj => row n j (by have := Finset.mem_range.mp hj; omega) p)
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib] at rows
  have last : w n (n+1+1) = 0 := by simp [w, C]
  have first : w n 0 = 0 := by simp [w]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub, last, first, sub_zero, mul_zero] at rows
  have h := (mul_eq_zero.mp rows).resolve_left (by positivity)
  have prev : (∑ j ∈ Finset.range (n+1+1), C n j ^ 2 * C (n+j) j) = B n := by
    rw [Finset.sum_range_succ]
    simp [C, B]
  rw [prev] at h
  have curr : (∑ j ∈ Finset.range (n+1+1), C (n+1) j ^ 2 * C (n+j+1) j) = B (n+1) := by
    simp [B, C, Nat.add_right_comm]
  rw [curr] at h
  have inp : (∑ j ∈ Finset.range (n+1+1), C (n+1) j * C n j *
      (if p then C (n+j) j else C (n+j+1) j)) = (input p (n+1) : ℚ) := by
    cases p <;> simp [input, C, Nat.add_right_comm]
  rw [inp] at h
  linarith

#print axioms linear_input
end AperyInputs

