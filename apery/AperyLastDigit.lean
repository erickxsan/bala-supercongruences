import AperyResidues
import Mathlib.Data.Nat.Choose.Basic

namespace AperyResidues
variable {p : ℕ} [Fact p.Prime]

theorem last_choose (k : ℕ) (hk : k < p) :
    (-1 : ZMod p)^k * ((p-1).choose k : ZMod p) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p-1) k)
    have hle : k ≤ p-1 := by omega
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_sub (by omega)] at h
    push_cast at h
    rw [ZMod.natCast_self] at h
    have hu : ((k+1 : ℕ) : ZMod p) ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (by omega) hk) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    apply mul_right_cancel₀ hu
    rw [pow_succ]
    push_cast
    linear_combination (norm := ring) -(-1 : ZMod p)^k*h + (k+1 : ZMod p)*ih (by omega)

theorem penultimate_choose (hp : 2 ≤ p) (k : ℕ) (hk : k < p) :
    (-1 : ZMod p)^k * ((p-2).choose k : ZMod p) = (k+1 : ZMod p) := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_mul_succ_eq (p-2) k)
  rw [show p-2+1=p-1 by omega] at h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show k ≤ p-1 by omega),Nat.cast_sub (show 1 ≤ p by omega)] at h
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination (norm := ring) -(-1 : ZMod p)^k*h + (k+1 : ZMod p)*last_choose k hk

#print axioms penultimate_choose
end AperyResidues
