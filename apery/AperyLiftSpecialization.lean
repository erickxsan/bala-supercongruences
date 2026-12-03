import AperyLiftFactor

namespace AperyLiftSpecialization
open Finset AperyLiftData AperyLiftLocal AperyReflection AperyLiftWeights AperyBernoulli
open OeisA363986Part23
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

noncomputable abbrev scalar (f : ModTwo p →+* R) := f.comp (reduce (p:=p))
noncomputable abbrev J (f : ModTwo p →+* R) (i : ℕ) := scalar f (invLocal p i)

theorem regular (f : ModTwo p →+* R) {i : ℕ} (hi : i+1<p) : (i+1:R)*J f i=1 := by
  simpa only [map_mul,map_add,map_one,map_natCast] using congrArg (scalar f) (inv_unit hi)

theorem moments (f : ModTwo p →+* R) (k : ℕ) :
    moment (J f) (p-1) k=scalar f (Hloc p k) := by simp [Hloc,moment,J,scalar]

theorem doubles (f : ModTwo p →+* R) :
    doubleMoment (J f) (p-1)=scalar f (zloc p) := by simp [zloc,doubleMoment,H,J,scalar]

theorem killed_tail (f : ModTwo p →+* R) (hp : 7≤p) (q : R) (hq : q*(p:R)=0) :
    q*(∑ i ∈ range (p-2), (J f i)^2*(J f (i+1))^3)=q*(-10) := by
  let t : localRat p := ∑ i ∈ range (p-2), (invLocal p i)^2*(invLocal p (i+1))^3
  have tv : (t:ℚ)=(∑ i ∈ range (p-2), (invAt i)^2*(invAt (i+1))^3) := by
    change (localRat p).subtype (∑ i ∈ range (p-2), _)=_
    rw [map_sum]; apply sum_congr rfl; intro i hi
    have lt := mem_range.mp hi
    simp only [map_mul,map_pow,Subring.subtype_apply,inv_val (show i+1<p by omega),
      inv_val (show i+1+1<p by omega)]
  obtain ⟨a,b,hb,hc,h⟩ := AperyLiftGamma.remainder_sum hp
  let x : localRat p := ⟨(a:ℚ)/b,⟨a,b,hb,hc,by simp⟩⟩
  have rel : t+10=(p:localRat p)*x := by
    apply Subtype.ext
    change (localRat p).subtype (t+10)=(localRat p).subtype ((p:localRat p)*x)
    simp only [map_add,map_mul,map_ofNat,map_natCast,Subring.subtype_apply,tv,x]
    rw [h]; ring
  have eq := congrArg (scalar f) rel
  simp only [map_add,map_ofNat,map_mul,map_natCast] at eq
  have jt : (∑ i ∈ range (p-2), (J f i)^2*(J f (i+1))^3)=scalar f t := by
    simp only [t,map_sum,map_mul,map_pow]
  rw [jt]
  linear_combination (norm := ring) q*eq+scalar f x*hq

#print axioms killed_tail
end AperyLiftSpecialization
