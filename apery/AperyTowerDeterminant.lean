import AperyTowerMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace AperyTowerMatrix
open Matrix AperyScaleSeven
variable {R : Type*} [CommRing R]

theorem block_append (t : R) (k l : ℕ) :
    block t (k+l) = block (t+k) l * block t k := by
  induction l with
  | zero => simp [block]
  | succ l ih =>
    change step (t+↑(k+l))*block t (k+l) = (step (t+k+l)*block (t+k) l)*block t k
    rw [ih,Matrix.mul_assoc,Nat.cast_add,add_assoc]

/-- Decomposition into m consecutive child blocks of length q. -/
def children (t : R) (q : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | m+1 => block (t+↑(q*m)) q * children t q m

theorem block_children (t : R) (q m : ℕ) :
    block t (q*m) = children t q m := by
  induction m with
  | zero => simp [children,block]
  | succ m ih => rw [Nat.mul_succ,block_append,ih,children]

theorem det_step (t : R) : (step t).det = -t^2*(t+1)^2 := by
  simp [step,Matrix.det_fin_two]

theorem det_block (t : R) (k : ℕ) :
    (block t (k+1)).det =
      (-1:R)^(k+1)*t^2*(t+k+1)^2*(factors t k)^4 := by
  induction k with
  | zero => simp [block,factors,det_step]
  | succ k ih =>
    change (step (t+↑(k+1))*block t (k+1)).det=_
    rw [Matrix.det_mul,det_step,ih,factors,pow_succ (-1:R) (k+1),Nat.cast_succ]
    ring

/-- Determinant of the normalized transfer at all odd lengths and all
regular arguments. This is the determinant used in the exceptional rank test. -/
theorem det_normalized {K : Type*} [Field K] (t : K) (k : ℕ) (hodd : Odd (k+1))
    (hq : (k+1:K)≠0) (hf : factors ((k+1:K)*t) k≠0) :
    (normalized t k).det = -t^2*(t+1)^2 := by
  dsimp only [normalized]
  rw [Matrix.det_smul,det_block,hodd.neg_one_pow]
  simp only [Fintype.card_fin]
  field_simp [hq,hf]
  ring

#print axioms block_children
#print axioms det_normalized
end AperyTowerMatrix
