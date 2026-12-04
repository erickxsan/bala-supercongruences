import AperyTowerEndpointDigit

namespace AperyTowerEndpoint
open Finset AperyDiagonal AperyLogBlocks AperyReflection

/-- The two linear inputs at opposite signs, with the parity factor
from the bilateral reflection. -/
def pairWeight (i : ℕ) : ℚ := (-1:ℚ)^i*(input true i:ℚ)*(input false i:ℚ)

private theorem weight_succ (i : ℕ) : 25*pairWeight (i+1) = (numerator i:ℚ) := by
  have u := AperyInputs.linear_input i true
  have v := AperyInputs.linear_input i false
  have bn (k : ℕ) : AperyInputs.B k=(BN k:ℚ) := by simp [AperyInputs.B,BN]
  simp only [bn,if_true,if_false,Bool.false_eq_true,one_mul] at u v
  dsimp only [pairWeight,numerator]
  push_cast
  linear_combination (norm := ring) ((-1:ℚ)^(i+1)*5*(input false (i+1):ℚ))*u +
      ((-1:ℚ)^(i+1)*((BN (i+1):ℚ)+2*(BN i:ℚ)))*v

theorem liftedT_pairs (N : ℕ) :
    liftedT N = 25 * ∑ i ∈ range N, pairWeight i*((i:ℚ)⁻¹)^2 := by
  cases N with
  | zero => simp [liftedT]
  | succ N =>
    rw [liftedT,Nat.add_sub_cancel,sum_range_succ' (fun i => pairWeight i*((i:ℚ)⁻¹)^2)]
    simp only [Nat.cast_zero,inv_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,add_zero,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [←mul_assoc,weight_succ]

/-- Exact unit/multiple decomposition of the bilateral endpoint in R12.
The second sum retains the product of the two scale differences. -/
theorem bilateral_split {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (t : ℕ) :
    let δ := fun s j => (input s (p*j):ℚ)-input s j
    (liftedT (p*t)-((p:ℚ)⁻¹)^2*liftedT t)/25 =
      (∑ i ∈ range (p*t), if p ∣ i then 0 else pairWeight i*((i:ℚ)⁻¹)^2) +
      ∑ j ∈ range t, (-1:ℚ)^j*((↑(p*j):ℚ)⁻¹)^2*
        (δ true j * δ false j + δ true j * input false j + (input true j:ℚ) * δ false j) := by
  intro δ
  let f := fun i => pairWeight i*((i:ℚ)⁻¹)^2
  have split : (∑ i ∈ range (p*t), f i) =
      (∑ i ∈ range (p*t), if p∣i then 0 else f i) + ∑ j ∈ range t, f (p*j) := by
    rw [AperyLucas.rectangles,AperyLucas.rectangles,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    conv_lhs => rw [hk,sum_range_succ',←hk]
    conv_rhs => arg 1; rw [hk,sum_range_succ',←hk]
    simp only [dvd_mul_right,if_true,add_zero]
    congr 1
    apply sum_congr rfl
    intro i hi
    have il := mem_range.mp hi
    have unit : ¬p∣p*j+(i+1) := fun h => Nat.not_dvd_of_pos_of_lt
      (by omega : 0 < i+1) (by omega : i+1 < p) ((Nat.dvd_add_iff_right (dvd_mul_right p j)).mpr h)
    rw [if_neg unit]
  rw [liftedT_pairs,liftedT_pairs]
  change (25*(∑ i ∈ range (p*t), f i)-((p:ℚ)⁻¹)^2*(25*(∑ j ∈ range t, f j)))/25 = _
  rw [split]
  have rearr (x y z w : ℚ) : (25*(x+y)-w*(25*z))/25=x+(y-w*z) := by ring
  rw [rearr,add_right_inj,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [f,pairWeight,δ]
  rw [pow_mul,((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow]
  push_cast
  rw [mul_inv_rev]
  ring

#print axioms liftedT_pairs
#print axioms bilateral_split
end AperyTowerEndpoint
