import AperyLiftLocal
import AperyLiftAuxiliary
import AperyLiftWeightedSums

namespace AperyLiftData
open Finset AperyBernoulli AperyLiftLocal AperyLiftWeights OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

def invLocal (p : ℕ) [Fact p.Prime] (i : ℕ) : localRat p :=
  if h : i+1<p then ⟨invAt i,inv_integral i h⟩ else 0

theorem inv_val {i : ℕ} (hi : i+1<p) : (invLocal p i : ℚ) = invAt i := by simp [invLocal,hi]

theorem inv_unit {i : ℕ} (hi : i+1<p) : (i+1:localRat p)*invLocal p i=1 := by
  apply Subtype.ext
  change (localRat p).subtype ((i+1:localRat p)*invLocal p i) = (1:ℚ)
  simp only [map_mul,map_add,map_natCast,map_one,Subring.subtype_apply,inv_val hi,invAt]
  field_simp

abbrev Hloc (p : ℕ) [Fact p.Prime] (k : ℕ) := moment (invLocal p) (p-1) k
abbrev zloc (p : ℕ) [Fact p.Prime] := doubleMoment (invLocal p) (p-1)
def Tloc (p : ℕ) [Fact p.Prime] : localRat p :=
  ∑ i ∈ range (p-1), (AperyLogBlocks.numerator i:localRat p)*(invLocal p i)^2

theorem Hval (k : ℕ) : (Hloc p k : ℚ)=powerSum k (p-1) := by
  change (localRat p).subtype (∑ i ∈ range (p-1), (invLocal p i)^k)=_
  rw [map_sum]; apply sum_congr rfl; intro i hi
  rw [map_pow]; change ((invLocal p i : ℚ))^k=_
  rw [inv_val (by have := mem_range.mp hi; omega)]

theorem Tval : (Tloc p : ℚ)=AperyLogBlocks.liftedT p := by
  change (localRat p).subtype (∑ i ∈ range (p-1), _)=_
  rw [map_sum]; apply sum_congr rfl; intro i hi
  simp only [map_mul,map_intCast,map_pow,Subring.subtype_apply,inv_val (by have := mem_range.mp hi; omega : i+1<p),
    invAt,Nat.cast_add,Nat.cast_one]

theorem zval (hp : 7≤p) : (zloc p : ℚ)=doubleSum p := by
  change (localRat p).subtype (∑ i ∈ range (p-1), _)=_
  conv_rhs => rw [doubleSum,← Nat.sub_add_cancel (by omega : 1≤p),sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,add_zero,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul,map_pow]
  simp only [H,map_sum,Subring.subtype_apply,inv_val (by have := mem_range.mp hi; omega : i+1<p)]
  rw [sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,add_zero,Nat.cast_add,Nat.cast_one,invAt]
  congr 1
  apply sum_congr rfl; intro j hj
  rw [inv_val (by have := mem_range.mp hi; have := mem_range.mp hj; omega),invAt]

/-- Representatives of the normalized even moments in the p-local rationals. -/
theorem scale_moment (hp : 7≤p) (k : ℕ) (hk : k=2 ∨ k=4) :
    ∃ h : localRat p, Hloc p k = (k:localRat p)*p*h := by
  have pos : 0<k := by omega
  obtain ⟨a,b,hb,hc,eq⟩ := harmonic_vanish (p:=p) k pos (by omega)
  have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos (by omega : k<p))
  let h : localRat p := ⟨(a:ℚ)/(b*k), ⟨a,b*k,Nat.mul_pos hb pos,hc.mul_right cop,by simp⟩⟩
  refine ⟨h,?_⟩
  apply Subtype.ext
  change (Hloc p k:ℚ)=(localRat p).subtype ((k:localRat p)*p*h)
  rw [Hval,eq]
  simp only [map_mul,map_natCast,Subring.subtype_apply,pow_one,h]
  have b0 : (b:ℚ)≠0 := by positivity
  have k0 : (k:ℚ)≠0 := by positivity
  field_simp

theorem third_zero (hp : 7≤p) : reduce (Hloc p 3)=0 := by
  apply (reduce_zero_iff _).mpr; rw [Hval]; exact AperyLiftGamma.odd_three hp

#print axioms scale_moment
#print axioms zval
end AperyLiftData
