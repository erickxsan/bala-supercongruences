import AperyTowerTree

namespace AperyTowerMatrix
open Finset Matrix Fractions

private theorem transfer_column (p a : ℕ) (hp : 0 < p) (i : Fin 2) : transfer p a 0 i 1=0 := by
  simp only [transfer,normalized,Nat.cast_zero,mul_zero,Matrix.smul_apply,smul_eq_mul]
  rw [block_head,Matrix.mul_apply]
  have col (k : Fin 2) : AperyScaleSeven.step (0:ℚ) k 1=0 := by
    fin_cases k <;> norm_num [AperyScaleSeven.step]
  simp [col]

theorem prefix_column {p : ℕ} [Fact p.Prime] (a : ℕ) (j : ℕ) (hj : 0 < j) (i : Fin 2) :
    digitPrefix p a 0 j i 1=0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      simp only [digitPrefix,Matrix.mul_one,digitStep,Nat.mul_zero,Nat.zero_add,
        Matrix.smul_apply,smul_eq_mul,transfer_column _ _ (Fact.out : p.Prime).pos,mul_zero]
    | succ j =>
      rw [digitPrefix,Matrix.mul_apply]
      exact sum_eq_zero (fun l _ => by rw [ih (Nat.succ_pos j),mul_zero])

private theorem sandwich_left (A B C : M ℚ) (col : ∀ i, A i 1=0) (j : Fin 2) :
    (A.transpose*B*C) 1 j=0 := by simp [Matrix.mul_apply,Matrix.transpose_apply,col]

private theorem sandwich_right (A B C : M ℚ) (col : ∀ i, C i 1=0) (j : Fin 2) :
    (A.transpose*B*C) j 1=0 := by simp [Matrix.mul_apply,col]

/-- On either axis the corresponding second initial coordinate is invisible. -/
theorem tree_axes {p : ℕ} [Fact p.Prime] (s : Bool) (a : ℕ) :
    (∀ d j, tree s p a 0 d 1 j=0) ∧ (∀ b j, tree s p a b 0 j 1=0) := by
  induction a with
  | zero => simp [tree]
  | succ a ih =>
    have bound (i : ℕ) (hi : i ∈ range p) : 0 < p-i := by have := mem_range.mp hi; omega
    constructor
    · intro d j
      rw [tree,Matrix.smul_apply,Matrix.sum_apply]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro i hi
      rw [Matrix.add_apply]
      by_cases z : i=0
      · simp [z,boundaryMatrix,digitPrefix,Matrix.mul_apply,ih.1]
      · have col := prefix_column (p:=p) a i (Nat.pos_of_ne_zero z)
        simp only [boundaryMatrix,if_neg z,Matrix.smul_apply,smul_eq_mul,
          sandwich_left _ _ _ col,mul_zero,add_zero]
    · intro b j
      rw [tree,Matrix.smul_apply,Matrix.sum_apply]
      apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro i hi
      rw [Matrix.add_apply]
      have edge0 : boundaryMatrix s p a b 0 i j 1=0 := by
        by_cases z : i=0
        · simp [z,boundaryMatrix]
        · simp only [boundaryMatrix,if_neg z,Matrix.smul_apply,smul_eq_mul,
            sandwich_right _ _ _ (prefix_column a _ (bound i hi)),mul_zero]
      rw [edge0,add_zero]
      by_cases z : p-1-i=0
      · simp [z,digitPrefix,Matrix.mul_apply,ih.2]
      · exact sandwich_right _ _ _ (prefix_column a _ (Nat.pos_of_ne_zero z)) j

#print axioms tree_axes
end AperyTowerMatrix
