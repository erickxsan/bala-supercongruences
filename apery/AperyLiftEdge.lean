import AperyFourth
import AperyLiftTest

namespace AperyLiftEdge
open Finset AperyVariation AperyReflection AperyLogBlocks

/-- The rational lifted obstruction expressed solely in terms of the two
endpoint coefficients of the terminating deformation. -/
theorem exact_edge {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (hp : 7 ≤ p) (w : K) (hw : phi w = 0) :
    (5*(w^2+w^3)-5) * (liftedT p : K) =
    ((p:K)-1)^2 * (value K (p-2)*Z w (p-1) - value K (p-1)*Z w (p-2)) +
    ((10*(w^2+w^3)-10)*value K (p-1)^2-5*value K (p-1)*value K (p-2))/((p:K)-1)^2 := by
  have bn (i : ℕ) : (i+2:K)^2 * value K (i+2) =
      middle K i * value K (i+1) + (i+1:K)^2 * value K i := by
    dsimp only [middle,value]
    exact_mod_cast bn_rec i
  have h := AperyWronskian.exact_boundary (value K) (Z w) (middle K) (p-2) (w^2+w^3)
    (fun i _ => bn i) (fun i _ => AperyInterior.fourth_exact w hw i)
    (by simp [value,BN]) (by norm_num [value,BN,sum_range_succ,Nat.choose])
    (Z_zero w) (initial_coefficients w hw).2.2
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have ho : Odd (p-2) := ⟨k-1,by omega⟩
  have he : Even (p-1) := ⟨k,by omega⟩
  have lift : (liftedT p : K) = ∑ i ∈ range (p-1), AperyWronskian.fullTerm (value K) i := by
    simp only [liftedT,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,
      Rat.cast_intCast,AperyLogBlocks.numerator,AperyWronskian.fullTerm,value]
    apply sum_congr rfl
    intro i _
    push_cast
    simp only [div_eq_mul_inv,inv_pow]
  rw [show p-2+1=p-1 by omega,ho.neg_one_pow,he.neg_one_pow,
    Nat.cast_sub (by omega : 2≤p)] at h
  rw [lift]
  convert h using 1 <;> push_cast <;> ring

/-- The two ordinary Apéry values occurring in the lifted Wronskian. -/
theorem ordinary_edge {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (BN (p-1) : ModTwo p) = 1 ∧ (BN (p-2) : ModTwo p) = -3+5*(p:ModTwo p) := by
  obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : Even (p-1) := ⟨k,by omega⟩
  have ho : Odd (p-2) := ⟨k-1,by omega⟩
  have base : B2 p (-1) = 1 := by change ((1:ℤ):ModTwo p)=1; simp
  have a := digit_transport hp (-1) 0 (by omega)
  have b := digit_transport hp (-1) 1 (by omega)
  have e0 : (p:ℤ)*(-1)+↑(0:ℕ) = Int.negSucc (p-1) := by omega
  have e1 : (p:ℤ)*(-1)+↑(1:ℕ) = Int.negSucc (p-2) := by omega
  rw [e0,base] at a
  rw [e1,base] at b
  have bz : BN 0 = 1 := by decide
  simp [B2,bilateral,he.neg_one_pow,AperyReflection.slope,bz] at a
  have b1 : B2 p (1:ℕ) = 3 := by norm_num [B2,bilateral,BN,sum_range_succ,Nat.choose]
  rw [b1] at b
  simp [B2,bilateral,ho.neg_one_pow,AperyReflection.slope] at b
  exact ⟨a,by linear_combination -b⟩

#print axioms exact_edge
#print axioms ordinary_edge
end AperyLiftEdge
