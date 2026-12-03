import AperyReflection
import AperyVariation
import Mathlib.Tactic

namespace AperyVariation
open AperyReflection

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]

/-- The binomial Apéry values in the field containing the deformation. -/
abbrev value (K : Type*) [Field K] (n : ℕ) : K := BN n

def middle (K : Type*) [Field K] (i : ℕ) : K := 11*(i+1 : K)*(i+2)+3

def FourthRecurrence (w : K) (p : ℕ) : Prop :=
  ∀ i < p-2, (i+2 : K)^2 * Z w (i+2) =
    middle K i * Z w (i+1) + (i+1 : K)^2 * Z w i -
    ((10-15*(w^2+w^3))*value K (i+2)/(i+2 : K)^2 +
    (10*(w^2+w^3)-10)*((i+1 : K)⁻¹^2+(i+2 : K)⁻¹^2)*value K (i+1) -
    5*value K i/(i+1 : K)^2)

theorem obstruction_of_variation (hp : 7 ≤ p) (w : K) (hw : phi w = 0)
    (hrec : FourthRecurrence w p)
    (hedge : 3*Z w (p-1)+Z w (p-2) = 10*(w^2+w^3)+5) (s : Bool) :
    obstruction p s = 0 := by
  let f := ZMod.castHom (dvd_refl p) K
  have fb (i : ℕ) : f (b p i) = value K i := map_natCast f _
  have hB (i : ℕ) : (i+2 : K)^2 * value K (i+2) =
      middle K i * value K (i+1) + (i+1 : K)^2 * value K i := by
    simpa only [map_pow,map_mul,map_add,map_ofNat,map_one,map_natCast,fb,middle] using
      congrArg f (rec (p:=p) i)
  have b1 : value K 1 = 3 := by norm_num [value,BN,Finset.sum_range_succ,Nat.choose]
  have bm : value K (p-2) = -3 := by
    have h := congrArg f (reflection (p:=p) (by omega) 1 (by omega))
    rw [show p-1-1=p-2 by omega] at h
    simpa [fb,b1] using h
  have bl : value K (p-2+1) = 1 := by
    rw [show p-2+1=p-1 by omega]
    simpa only [fb,map_one] using congrArg f (last (p:=p))
  have h5 : (5 : K) ≠ 0 := by
    have h : ((5 : ℕ) : K) ≠ 0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 5 < p)) ((CharP.cast_eq_zero_iff K p 5).mp e)
    exact h
  have vunit : 5*(w^2+w^3)-5 ≠ 0 := by
    have hv : (w^2+w^3)^2+(w^2+w^3)-1 = 0 := by
      dsimp [phi] at hw
      linear_combination (w^2+w-1)*hw
    intro he
    have h1 : 5*((w^2+w^3)-1)=0 := by linear_combination he
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h5)
    rw [h2] at hv
    norm_num at hv
  have hi : ((p-2 : ℕ) : K)+1 = -1 := by
    rw [Nat.cast_sub (by omega)]
    simp
    <;> ring
  have hodd : Odd (p-2) := by
    obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact ⟨k-1,by omega⟩
  have hs := AperyWronskian.cancellation (value K) (Z w) (middle K) (p-2) (w^2+w^3)
    (fun i _ => hB i) hrec (by simp [value,BN]) b1 (Z_zero w)
    (initial_coefficients w hw).2.2 bm bl (by simpa [show p-2+1=p-1 by omega] using hedge)
    hi (hodd.neg_one_pow) vunit
  rw [show p-2+1=p-1 by omega] at hs
  have h := congrArg f (obstruction_formula (p:=p) (by omega) s)
  have hmap (i : ℕ) : f (AperyWronskian.fullTerm (b p) i) =
      AperyWronskian.fullTerm (value K) i := by
    simp only [AperyWronskian.fullTerm,map_div₀,map_mul,map_add,map_sub,map_pow,map_ofNat,map_one,map_natCast,map_neg,fb]
  rw [map_mul,map_sum] at h
  simp_rw [hmap] at h
  rw [hs] at h
  have h25 : (25 : K) ≠ 0 := by simpa only [show (25 : K) = 5*5 by norm_num] using mul_ne_zero h5 h5
  have hfactor : f (if s then (25 : ZMod p) else -25) ≠ 0 := by
    cases s
    · change f (-25) ≠ 0
      rw [map_neg,map_ofNat,neg_ne_zero]
      exact h25
    · change f 25 ≠ 0
      rw [map_ofNat]
      exact h25
  apply f.injective
  simpa only [map_zero] using (mul_eq_zero.mp h).resolve_left hfactor

#print axioms obstruction_of_variation
end AperyVariation
