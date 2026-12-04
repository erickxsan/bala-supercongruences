import AperyTowerR13Arguments
import AperyTowerBilateralReduction

namespace AperyTowerEndpoint
open Finset AperyTowerHarmonic AperyLiftLocal AperyLogBlocks OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

/-- Integral form of the squared-scale bilateral sum before division by 25. -/
def localMass (p : ℕ) [Fact p.Prime] (a : ℕ) : localRat p :=
  ∑ i ∈ range (p^a-1), (numerator i : localRat p)*(scaleArgument p a (i+1))^2

theorem localMass_val (a : ℕ) :
    (localMass p a : ℚ) = ((p^a:ℕ):ℚ)^2*liftedT (p^a) := by
  change (localRat p).subtype _=_
  simp only [localMass,map_sum,map_mul,map_intCast,map_pow,liftedT,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  change _*(scaleArgument p a (i+1):ℚ)^2=_
  rw [scaleArgument_value a _ (by omega) (by omega)]
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem bilateral_of_local {a : ℕ} (hp : 7≤p)
    (h : (p:localRat p)^(3*(a+1))∣localMass p (a+1)-localMass p a) :
    pDvdRat p (3*(a+1)) (endpointMass p (a+1)-endpointMass p a) := by
  obtain ⟨c,hc⟩ := h
  have e := congrArg (localRat p).subtype hc
  simp only [map_sub,map_mul,map_pow,map_natCast,Subring.subtype_apply,localMass_val,Nat.cast_pow] at e
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<5) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have d := pDvdRat_mul (AperyBernoulli.prime_power (p:=p) (3*(a+1)))
    (pDvdRat_mul c.property (pDvdRat_mul inv inv))
  simp only [add_zero,Nat.cast_ofNat] at d
  convert d using 1
  dsimp only [endpointMass]
  linear_combination (norm := ring) e/25

#print axioms bilateral_of_local
end AperyTowerEndpoint
