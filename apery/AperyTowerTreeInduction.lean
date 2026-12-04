import AperyTowerTreeBounds
import AperyTowerTreeOrigin

namespace AperyTowerMatrix
open Finset Matrix Fractions OeisA363986Part23 AperyBernoulli

noncomputable def treeDiff (s : Bool) (p a b d : ℕ) := tree s p (a+1) b d-tree s p a b d

/-- A uniform bound together with the gain at a pair of parent arguments. -/
def TreeBound (s : Bool) (p a v extra : ℕ) : Prop :=
  ∀ (r b d B D : ℕ), (p:ℤ)^r∣(B:ℤ)-b → (p:ℤ)^r∣(D:ℤ)-d →
    PairedM p (r+extra) v (treeDiff s p a b d) (treeDiff s p a B D)

variable {p : ℕ} [Fact p.Prime]

theorem tree_initial (hp : 7≤p) (s : Bool) : TreeBound s p 0 2 1 := by
  intro r b d B D hb hd
  simpa only [treeDiff,show ∀ n m, tree s p 0 n m=0 by intros; rfl,sub_zero] using tree_pair hp s 1 hb hd

/-- If the lower difference has its full cubic gain, subdivision gives the
penultimate digit of the next matrix. Its residue is constant on both parents. -/
theorem tree_advance (hp : 7≤p) (s : Bool) (a : ℕ)
    (lower : TreeBound s p a (3*(a+1)) 0) :
    TreeBound s p (a+1) (3*(a+1)+2) 1 := by
  intro r b d B D hb hd
  unfold treeDiff
  change PairedM _ _ _ ((p:ℚ)^2 • (∑ i ∈ range p, _) - (p:ℚ)^2 • (∑ i ∈ range p, _)) ((p:ℚ)^2 • (∑ i ∈ range p, _) - (p:ℚ)^2 • (∑ i ∈ range p, _))
  simp only [←smul_sub,←sum_sub_distrib]
  rw [Nat.add_comm (3*(a+1)) 2]
  apply pairedM_scale (r:=2) (paired_const (prime_power (p:=p) 2))
  apply pairedM_sum
  intro i hi
  have il := mem_range.mp hi
  let j := p-1-i
  have jl : j < p := by dsimp only [j]; omega
  have db := child_close hb i
  have dd := child_close hd j
  have old := lower (r+1) (p*b+i) (p*d+j) (p*B+i) (p*D+j) db dd
  have hT := tree_pair hp s (a+1) db dd
  have high : PairedM p (r+1) 0 (tree s p (a+1) (p*b+i) (p*d+j)) (tree s p (a+1) (p*B+i) (p*D+j)) :=
    fun u v => ⟨pDvdRat_mono (by decide : 0≤2) (hT u v).1,
      pDvdRat_mono (by omega : 0+(r+1)≤2+(r+1+1)) (hT u v).2⟩
  obtain ⟨loB,dB⟩ := prefix_pair hp a hb i il
  obtain ⟨loD,dD⟩ := prefix_pair hp a hd j jl
  have hiB := (prefix_pair hp (a+1) hb i il).1
  have edges := (boundary_pair hp s a i il hb hd).2
  have split (b d : ℕ) :
      (sandwich (digitPrefix p (a+1) b i) (tree s p (a+1) (p*b+i) (p*d+j)) (digitPrefix p (a+1) d j)+
          boundaryMatrix s p (a+1) b d i)-
      (sandwich (digitPrefix p a b i) (tree s p a (p*b+i) (p*d+j)) (digitPrefix p a d j)+
          boundaryMatrix s p a b d i) =
      sandwich (digitPrefix p a b i) (treeDiff s p a (p*b+i) (p*d+j)) (digitPrefix p a d j)+
      sandwich (digitPrefix p (a+1) b i) (tree s p (a+1) (p*b+i) (p*d+j)) (digitPrefix p (a+1) d j-digitPrefix p a d j)+
      sandwich (digitPrefix p (a+1) b i-digitPrefix p a b i) (tree s p (a+1) (p*b+i) (p*d+j)) (digitPrefix p a d j)+
      (boundaryMatrix s p (a+1) b d i-boundaryMatrix s p a b d i) := by
    simp only [sandwich,treeDiff,Matrix.mul_sub,Matrix.sub_mul,transpose_sub]
    abel
  dsimp only [sandwich,j] at split
  change PairedM _ _ _ (_-_) (_-_)
  rw [show _ = _ from split b d,show _ = _ from split B D]
  exact pairedM_add (pairedM_add (pairedM_add
    (by simpa only [Nat.zero_add,Nat.add_zero,sandwich,j] using sandwich_pair loB old loD)
    (by simpa only [Nat.zero_add,sandwich,j] using sandwich_pair hiB high dD))
    (by simpa only [Nat.add_zero,sandwich,j] using sandwich_pair dB high loD)) edges

/-- Vanishing of the one upper-left scalar at the origin raises the full
matrix to cubic precision at every pair of parent indices. -/
theorem promote_origin (s : Bool) (a : ℕ) (weak : TreeBound s p a (3*a+2) 1)
    (origin : pDvdRat p (3*(a+1)) (treeDiff s p a 0 0 0 0)) :
    TreeBound s p a (3*(a+1)) 0 := by
  have at0 (i j : Fin 2) : pDvdRat p (3*(a+1)) (treeDiff s p a 0 0 i j) := by
    fin_cases i <;> fin_cases j
    · exact origin
    · simp [treeDiff,(tree_axes (p:=p) s (a+1)).2,(tree_axes (p:=p) s a).2,pDvdRat_zero]
    · simp [treeDiff,(tree_axes (p:=p) s (a+1)).1,(tree_axes (p:=p) s a).1,pDvdRat_zero]
    · simp [treeDiff,(tree_axes (p:=p) s (a+1)).1,(tree_axes (p:=p) s a).1,pDvdRat_zero]
  intro r b d B D hb hd i j
  have L := (weak 0 0 0 b d (by simp) (by simp) i j).2
  have dv := (weak r b d B D hb hd i j).2
  rw [show 3*a+2+(0+1)=3*(a+1) by omega] at L
  refine ⟨by simpa only [sub_add_cancel] using pDvdRat_add L (at0 i j),?_⟩
  exact pDvdRat_mono (by omega : 3*(a+1)+(r+0)≤3*a+2+(r+1)) dv

#print axioms tree_advance
#print axioms promote_origin
end AperyTowerMatrix
