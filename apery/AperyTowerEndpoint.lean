import AperyHeightTwo

namespace AperyTowerEndpoint
open Finset PowerSeries AperyWronskian AperyReflection AperyVariation AperyLogBlocks
open scoped PowerSeries

/-- Formula (R15) for every odd index, including the empty sum at n=1.
Rescaling the deformation absorbs the fourth power of the index. -/
theorem exact_rescaled {K : Type*} [Field K] [CharZero K] (w : K) (hw : phi w=0)
    (n : ℕ) (odd : Odd n) :
    let v := w^2+w^3
    let B := value K
    (5*v-5)*(n:K)^2*(liftedT n:K) =
      -coeff 4 (C (B (n-1))*rescale (n:K) (Y w n) - C (B n)*rescale (n:K) (Y w (n-1))) -
        (10-15*v)*B (n-1)*B n - (10*v-10)*B (n-1)^2 := by
  intro v B
  cases n with
  | zero => simp at odd
  | succ k =>
    have even : Even k := by obtain ⟨t,ht⟩ := odd; exact ⟨t,by omega⟩
    have bn (i : ℕ) : (i+2:K)^2 * B (i+2) =
        middle K i * B (i+1) + (i+1:K)^2 * B i := by
      dsimp only [B,middle,value]; exact_mod_cast bn_rec i
    have h := exact_boundary B (Z w) (middle K) k v (fun i _ => bn i)
      (fun i _ => AperyInterior.fourth_exact w hw i)
      (by simp [B,value,BN]) (by norm_num [B,value,BN,sum_range_succ,Nat.choose])
      (Z_zero w) (initial_coefficients w hw).2.2
    have lift : (liftedT (k+1):K)=∑ i ∈ range k, fullTerm B i := by
      simp only [liftedT,Nat.add_sub_cancel,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,
        Rat.cast_natCast,Rat.cast_intCast,AperyLogBlocks.numerator,fullTerm,B,value]
      apply sum_congr rfl
      intro i _
      push_cast
      simp only [div_eq_mul_inv,inv_pow]
    rw [sum_range_succ,fullTerm,even.neg_one_pow,odd.neg_one_pow] at h
    rw [lift,Nat.add_sub_cancel]
    simp only [map_sub,coeff_C_mul,coeff_rescale,Nat.cast_add,Nat.cast_one]
    change _ = -(B k*((k+1:K)^4*Z w (k+1))-B (k+1)*((k+1:K)^4*Z w k))-_ - _
    have nz : (k+1:K)≠0 := Nat.cast_add_one_ne_zero k
    field_simp [nz] at h
    linear_combination (norm := ring) h

/-- The bilateral defect X evaluated at an integral scale. -/
def defect (n : ℕ) : ℚ := (n:ℚ)^2*partialSum (n-1)

theorem first_normalized_digit {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    OeisA363986Part23.pDvdRat p 4 (defect p-defect 1) := by
  have h := OeisA363986Part23.pDvdRat_mul (AperyBernoulli.prime_power (p:=p) 2) (partialSum_dvd hp)
  simpa [defect,partialSum] using h

#print axioms exact_rescaled
#print axioms first_normalized_digit
end AperyTowerEndpoint
