import AperyTowerR13Harmonic

namespace AperyTowerHarmonic
open Finset AperyBernoulli AperyLiftLocal AperyTowerTriangular AperyExpTransport OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

def cubicBlock (p : ℕ) [Fact p.Prime] (b : ℕ) : localRat p :=
  ∑ j ∈ range p, (unitInverse p (p*b+j))^3
def nestedBlock (p : ℕ) [Fact p.Prime] (b : ℕ) : localRat p :=
  ∑ j ∈ range p, (unitInverse p (p*b+j))^2 * ∑ i ∈ range (p*b+j), unitInverse p i

private theorem urep (i : ℕ) : represents p (unitInverse p i:ℚ) ((i:ZMod p)⁻¹) := by
  by_cases d : p∣i
  · simpa [unitInverse,d,(ZMod.natCast_eq_zero_iff ..).mpr d] using rep_zero (p:=p)
  · simpa [unitInverse,d] using rep_inv i d

private theorem moment_zero {k : ℕ} (lt : k < p-1) :
    (∑ i ∈ range p, ((i:ZMod p)⁻¹)^k)=0 := by
  rw [AperyResidues.sum_range_field (fun x : ZMod p => x⁻¹^k)]
  have e := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x : ZMod p => x^k)
  exact e.trans (FiniteField.sum_pow_lt_card_sub_one _ k (by simpa using lt))

private theorem prefix_mod (hp : 7≤p) (b j : ℕ) :
    (∑ i ∈ range (p*b+j), (i:ZMod p)⁻¹)=∑ i ∈ range j,(i:ZMod p)⁻¹ := by
  have z : (∑ i ∈ range p, (i:ZMod p)⁻¹)=0 := by simpa using moment_zero (k:=1) (by omega)
  rw [sum_range_add,AperyLucas.rectangles]
  simp [z]

private theorem rep_local_sum {ι : Type*} (S : Finset ι) (F : ι → localRat p) (g : ι → ZMod p)
    (h : ∀ i ∈ S, represents p (F i:ℚ) (g i)) : represents p ((∑ i ∈ S,F i:localRat p):ℚ) (∑ i ∈ S,g i) := by
  change represents p ((localRat p).subtype _) _
  rw [map_sum]
  exact rep_sum S h

theorem shifted_moments (hp : 7≤p) (b : ℕ) :
    (p:localRat p)∣cubicBlock p b ∧ (p:localRat p)∣nestedBlock p b-nestedSum p := by
  have inv (j : ℕ) : represents p (unitInverse p (p*b+j):ℚ) ((j:ZMod p)⁻¹) := by
    simpa using urep (p:=p) (p*b+j)
  have cube := rep_local_sum (range p) (fun j => (unitInverse p (p*b+j))^3) (fun j => ((j:ZMod p)⁻¹)^3)
    (fun j _ => by simpa only [pow_succ,pow_zero,one_mul,Subring.coe_mul] using
      (rep_mul (rep_mul (inv j) (inv j)) (inv j)))
  rw [moment_zero (k:=3) (by omega)] at cube
  have t (b : ℕ) : represents p (nestedBlock p b:ℚ)
      (∑ j ∈ range p, ((j:ZMod p)⁻¹)^2*∑ i ∈ range j,(i:ZMod p)⁻¹) := by
    apply rep_local_sum
    intro j _
    have u := urep (p:=p) (p*b+j)
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add] at u
    have v := rep_local_sum (range (p*b+j)) (unitInverse p) (fun i => (i:ZMod p)⁻¹) (fun i _ => urep i)
    rw [prefix_mod hp b j] at v
    simpa only [pow_two,Subring.coe_mul] using rep_mul (rep_mul u u) v
  have neg : represents p (-1) (-1) := ⟨-1,1,by simp,by simp,by simp⟩
  have diff := rep_add (t b) (rep_mul neg (t 0))
  have n0 : nestedBlock p 0=nestedSum p := by simp [nestedBlock,nestedSum]
  rw [n0] at diff
  constructor
  · simpa only [pow_one] using local_dvd (cubicBlock p b) 1 (rep_to_zero cube)
  · apply (show ∀ x : localRat p, pDvdRat p 1 (x:ℚ) → (p:localRat p)∣x from fun x h => by
      simpa only [pow_one] using local_dvd x 1 h)
    exact rep_to_zero (by simpa [sub_eq_add_neg] using diff)

#print axioms shifted_moments
end AperyTowerHarmonic
