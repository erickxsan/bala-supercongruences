import AperyRecurrence
namespace AperyTables
open AperyDiagonal AperyInputs

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

theorem toSum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = sumN f n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Finset.sum_range_succ, ih, sumN]

def block (P : ℕ → Prop) (lo len : ℕ) := ∀ k : Fin len, P (lo+k.val)

theorem appendBlock {P : ℕ → Prop} {lo a b : ℕ}
    (l : block P lo a) (r : block P (lo+a) b) : block P lo (a+b) := by
  intro k
  by_cases h : k.val < a
  · exact l ⟨k,h⟩
  · have h' : k.val-a < b := by have := k.isLt; omega
    simpa [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt h)] using r ⟨k.val-a,h'⟩

theorem checkB (N : ℕ) (b : ℕ → ℕ) (h0 : b 0 = 1) (h1 : b 1 = 3)
    (rec : ∀ k : Fin N, (k.val+2)^2*b (k.val+2) =
     (11*(k.val+1)*(k.val+2)+3)*b (k.val+1)+(k.val+1)^2*b k.val) :
    ∀ k ≤ N+1, B k = (b k : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => norm_num [B,h0]
    | 1 => norm_num [B,h1, Finset.sum_range_succ, Nat.choose]
    | k+2 =>
      have h := AperyRecurrence.recurrence k
      rw [ih (k+1) (by omega) (by omega), ih k (by omega) (by omega)] at h
      apply mul_left_cancel₀ (show (k+2 : ℚ)^2 ≠ 0 by positivity)
      rw [h]
      exact_mod_cast (rec ⟨k,by omega⟩).symm

theorem checkInput (p : Bool) (b c : ℕ → ℕ) (N : ℕ)
    (hb : ∀ k ≤ N, B k = (b k : ℚ))
    (hc : ∀ k : Fin N, if p then 5*c k.val = b (k.val+1)+2*b k.val
                              else 5*c k.val+b k.val = 2*b (k.val+1)) :
    ∀ k : Fin N, input p (k.val+1) = c k.val := by
  intro k
  have h := linear_input k.val p
  rw [hb (k.val+1) (by have := k.isLt; omega), hb k.val (by have := k.isLt; omega)] at h
  have hc' := hc k
  cases p <;> simp at h hc'
  all_goals
    apply Nat.cast_injective (R := ℚ)
    push_cast at *
    first
    | have eq : (5 : ℚ)*c k.val + b k.val = 2*b (k.val+1) := by exact_mod_cast hc'
      linarith
    | have eq : (5 : ℚ)*c k.val = b (k.val+1)+2*b k.val := by exact_mod_cast hc'
      linarith

theorem certify (p : Bool) (n : ℕ) (a c : ℕ → ℕ)
    (h0 : a 0 = 1) (hc : ∀ k : Fin n, input p (k.val+1) = c k.val)
    (hr : block (fun k => a (k+1)*(k+1) = sumN (fun i => n*c i*a (k-i)) (k+1)) 0 n) :
    u p n = (a n : ℚ) := by
  apply table _ _ _ h0
  intro k
  have row := hr k
  simp only [Nat.zero_add] at row
  rw [row, ← toSum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hc ⟨i,by have := Finset.mem_range.mp hi; omega⟩
  rw [h]
end AperyTables

