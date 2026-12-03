import AperyReflection
import Mathlib.Tactic

namespace AperySecondScalar
open AperyReflection
variable {p : ℕ} [Fact p.Prime]

def D (p : ℕ) [Fact p.Prime] := ∑ i ∈ Finset.range p, (-1 : ZMod p)^i * (b p i)^2

private theorem sign_sq (k : ℕ) : ((-1 : ZMod p)^k)^2=1 := by rw [← pow_mul,pow_mul',neg_one_sq,one_pow]

private theorem back (n i : ℕ) (hi : i ≤ n) :
    (-1 : ZMod p)^(n-i) = (-1 : ZMod p)^n * (-1 : ZMod p)^i := by
  calc
    _ = (-1 : ZMod p)^(n-i) * ((-1 : ZMod p)^i)^2 := by rw [sign_sq,mul_one]
    _ = _ := by rw [pow_two,← mul_assoc,← pow_add,Nat.sub_add_cancel hi]

theorem weighted_sums (hp : 7 ≤ p) :
    (2 * ∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*(-1)^(i+1)*b p i*(2*b p (i+1)-b p i)) = D p ∧
    (2 * ∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*(-1)^(i+1)*b p (i+1)*(b p (i+1)+2*b p i)) = -D p := by
  let A := fun i : ℕ => (-1 : ZMod p)^i*(b p i)^2
  let S := ∑ i ∈ Finset.range p, (i : ZMod p)*A i
  let M := fun i : ℕ => (i+1 : ZMod p)*(-1)^(i+1)*b p i*b p (i+1)
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ev : Even (p-1) := ⟨k,by omega⟩
  have od : Odd (p-1-1) := ⟨k-1,by omega⟩
  have hA (i : ℕ) (hi : i < p) : A (p-1-i)=A i := by
    dsimp only [A]
    rw [reflection (by omega) i hi,back (p-1) i (by omega),ev.neg_one_pow,mul_pow,sign_sq,one_mul,one_mul]
  have hS : S = -(D p)-S := by
    unfold S
    conv => lhs; rw [← Finset.sum_range_reflect (fun i : ℕ => (i : ZMod p)*A i) p]
    change _ = -(∑ i ∈ Finset.range p, A i)-_
    rw [← Finset.sum_neg_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [hA i h,Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one]
    ring
  have hM (i : ℕ) (hi : i<p-1) : M (p-1-1-i) = -M i := by
    let l := p-1-1-i
    have h1 : b p l = (-1 : ZMod p)^(i+1)*b p (i+1) := by
      simpa only [show p-1-(i+1)=l by dsimp [l]; omega] using reflection (p:=p) (by omega) (i+1) (by omega)
    have h2 : b p (l+1) = (-1 : ZMod p)^i*b p i := by
      rw [show l+1=p-1-i by dsimp [l]; omega,reflection (by omega) i (by omega)]
    have sl : (-1 : ZMod p)^l = -(-1)^i := by dsimp only [l]; rw [back _ i (by omega),od.neg_one_pow,neg_one_mul]
    have il : (l:ZMod p) = -2-i := by simp [l,Nat.cast_sub (show i≤p-1-1 by omega),Nat.cast_sub (show 1≤p-1 by omega),Nat.cast_sub (show 1≤p by omega)]; ring
    change M l = -M i
    dsimp only [M]
    rw [pow_succ (-1 : ZMod p) l,sl,h1,h2,pow_succ (-1 : ZMod p) i,il]
    linear_combination (norm := ring) ((i+1 : ZMod p)*(-1)^i*b p i*b p (i+1))*sign_sq (p:=p) i
  have mix : (∑ i ∈ Finset.range (p-1), M i) = 0 := by
    have eq := Finset.sum_range_reflect M (p-1)
    rw [Finset.sum_congr rfl (fun i hi => hM i (Finset.mem_range.mp hi)),Finset.sum_neg_distrib] at eq
    have two : (2 : ZMod p) ≠ 0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p)) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    apply (mul_eq_zero.mp ?_).resolve_left two
    linear_combination -eq
  have hp' : p-1+1=p := by omega
  have t1 : ∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*A i = S+D p := by
    change _ = (∑ i ∈ Finset.range p, (i : ZMod p)*A i) + (∑ i ∈ Finset.range p, A i)
    rw [← Finset.sum_add_distrib]
    conv => rhs; arg 1; rw [← hp']
    rw [Finset.sum_range_succ]
    have hz : ((p-1 : ℕ) : ZMod p) = -1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hz,neg_one_mul,neg_add_cancel,add_zero]
    apply Finset.sum_congr rfl
    intros; ring
  have t2 : ∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*A (i+1)=S := by
    dsimp only [S]
    conv => rhs; arg 1; rw [← hp']
    rw [Finset.sum_range_succ']; simp
  constructor
  · have split : (∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*(-1)^(i+1)*b p i*(2*b p (i+1)-b p i)) =
        2*(∑ i ∈ Finset.range (p-1), M i) + (∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*A i) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros
      dsimp [M,A]; rw [pow_succ]; ring
    rw [split,mix,t1]; linear_combination hS
  · have split : (∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*(-1)^(i+1)*b p (i+1)*(b p (i+1)+2*b p i)) =
        2*(∑ i ∈ Finset.range (p-1), M i) + (∑ i ∈ Finset.range (p-1), (i+1 : ZMod p)*A (i+1)) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros
      dsimp [M,A]; ring
    rw [split,mix,t2]; linear_combination hS

#print axioms weighted_sums
end AperySecondScalar
