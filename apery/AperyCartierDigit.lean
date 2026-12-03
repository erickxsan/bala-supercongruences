import AperyReflection
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

namespace AperyCartierDigit
open AperyDiagonal AperyReflection AperyLucas PowerSeries
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

def digit (p : ℕ) [Fact p.Prime] (s : Bool) (k : ℕ) : ZMod p := (input s k : ZMod p)/(k : ZMod p)

noncomputable def logDigit (p : ℕ) [Fact p.Prime] (s : Bool) : (ZMod p)⟦X⟧ :=
  PowerSeries.mk (digit p s)

theorem square_digit (s : Bool) (h : ℕ) :
    coeff (p*(h+1)) (logDigit p s ^2) =
      -(obstruction p s)*∑ b ∈ Finset.range (h+1), F p b b b*F p (h-b) (h-b) (h-b) := by
  let N := p*(h+1)
  let term := fun k => digit p s k*digit p s (N-k)
  have fin : coeff N (logDigit p s ^2) = ∑ k ∈ Finset.range N, term k := by
    simp only [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,logDigit,coeff_mk]
    rw [Finset.sum_range_succ]
    simp [term,digit]
  rw [show p*(h+1)=N from rfl,fin]
  change (∑ k ∈ Finset.range (p*(h+1)), term k) = _
  rw [rectangles,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hle : b ≤ h := by have := Finset.mem_range.mp hb; omega
  have hp := (Fact.out : p.Prime).pos
  have hsplit (j : ℕ) (hj : j<p) : N-(p*b+j) = p*(h-b)+(p-j) := by
    have eqn : N=p*b+p*(h-b)+p := by dsimp [N]; rw [← Nat.mul_add,Nat.add_sub_of_le hle,Nat.mul_succ]
    rw [eqn]; omega
  have orig : ∑ j ∈ Finset.range p, term (p*b+j) =
      ∑ i ∈ Finset.range (p-1), term (p*b+(i+1)) := by
    conv => lhs; arg 1; rw [← Nat.sub_add_cancel (show 1≤p by omega)]
    rw [Finset.sum_range_succ']
    simp [term,digit]
  rw [orig,obstruction,← Finset.sum_neg_distrib,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hcomp : p-(i+1)=p-1-i := by omega
  have hneg : ((p-(i+1) : ℕ) : ZMod p) = -((i+1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub]
  dsimp only [term,digit]
  rw [hsplit _ (by omega),input_lucas s b (i+1) (by omega) (by omega),
    input_lucas s (h-b) (p-(i+1)) (by omega) (by omega)]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one] at hneg ⊢
  rw [hneg,hcomp]
  simp only [div_eq_mul_inv,inv_neg,← inv_pow]
  ring

#print axioms square_digit
end AperyCartierDigit
