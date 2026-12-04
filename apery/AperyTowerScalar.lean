import AperyTowerPropagation

namespace AperyTowerMatrix
open Finset Matrix Fractions AperyTowerPair AperyDiagonal AperyExpTransport AperyTowerTransport
open AperyTowerPure PowerSeries OeisA363986Part23 AperyBernoulli AperyReflection
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]

private theorem orbit_res (hp : 7≤p) (a n : ℕ) (i : Fin 2) :
    Paired p 1 0 (orbit n i) (orbit (p^a*n) i) := by
  have low := (orbit_pair hp 0 n i).1
  simp only [pow_zero,one_mul] at low
  refine ⟨low,?_⟩
  induction a with
  | zero => simp [pDvdRat_zero]
  | succ a ih =>
    have next := pDvdRat_mono (by omega : 1 ≤ 3*(a+1)) (orbit_gain hp a n i)
    simpa only [Nat.zero_add,sub_add_sub_cancel] using pDvdRat_add next ih

private theorem form_compare {k e : ℕ} {A B : M ℚ} {u v w x : Fin 2 → ℚ}
    (m : PairedM p k e A B) (a : ∀ i, Paired p k 0 (u i) (v i))
    (b : ∀ i, Paired p k 0 (w i) (x i)) :
    Paired p k e (form A u w) (form B v x) := by
  unfold form dotProduct
  apply paired_sum
  intro i _
  have h := paired_sum (S:=univ) (fun j _ => paired_mul (m i j) (b j))
  simpa only [Nat.zero_add,Nat.add_zero,Matrix.mulVec,dotProduct] using paired_mul (a i) h

private theorem origin_form (s : Bool) (a b d : ℕ) :
    form (treeDiff s p a 0 0) (orbit b) (orbit d)=
      treeDiff s p a 0 0 0 0*(BN b:ℚ)*BN d := by
  simp only [form,Matrix.mulVec,dotProduct,Fin.sum_univ_two,treeDiff,Matrix.sub_apply,
    (tree_axes (p:=p) s (a+1)).1,(tree_axes (p:=p) s (a+1)).2,
    (tree_axes (p:=p) s a).1,(tree_axes (p:=p) s a).2,sub_zero,zero_mul,mul_zero,add_zero]
  change (BN b:ℚ)*(_*(BN d:ℚ))=_
  ring

theorem block_scalar (hp : 7≤p) (s : Bool) (a : ℕ) (weak : TreeBound s p a (3*a+2) 1) (b d : ℕ) :
    pDvdRat p (3*(a+1)) ((p:ℚ)^(2*a)*relativeBlock s p a b d-
      treeDiff s p a 0 0 0 0*(BN b:ℚ)*BN d) := by
  let e := 3*(a+1)
  have high := tree_pair hp s (a+1) (b:=b) (B:=b) (d:=d) (D:=d) (r:=0) (by simp) (by simp)
  have fixed : PairedM p e 0 (tree s p (a+1) b d) (tree s p (a+1) b d) := fun i j =>
    paired_const (pDvdRat_mono (by decide : 0≤2) (high i j).1)
  have first := (form_compare fixed (orbit_pair hp a b) (orbit_pair hp a d)).2
  have second := (form_compare (weak 0 0 0 b d (by simp) (by simp)) (orbit_res hp a b) (orbit_res hp a d)).2
  rw [show 3*a+2+(0+1)=e by dsimp [e]; omega,origin_form] at second
  simp only [Nat.zero_add,tree_orbit] at first
  have low := tree_orbit (p:=p) s a b d
  have dist (A B : M ℚ) (v w : Fin 2 → ℚ) : form (A-B) v w = form A v w-form B v w := by
    simp only [form,sub_mulVec,dotProduct_sub]
  rw [treeDiff,dist,low] at second
  convert pDvdRat_add first second using 1
  simp only [relativeBlock,show 2*(a+1)=2*a+2 by omega,pow_add (p:ℚ) (2*a) 2]
  ring

/-- Scalar propagation of the obstruction from p^a to p^a h, with the precise
Apéry convolution multiplier and only lower-height hypotheses. -/
theorem scalar_propagation (hp : 7≤p) (s : Bool) (a : ℕ)
    (lower : ∀ b < a, ∀ h, pDvdRat p (b+3)
      (coeff (p^b*h) (obstruction p (Fact.out : p.Prime).ne_zero s))) (h : ℕ) :
    pDvdRat p (a+3) (coeff (p^a*h) (obstruction p (Fact.out : p.Prime).ne_zero s)-
      (AperyLogBlocks.convZ h:ℚ)*coeff (p^a) (obstruction p (Fact.out : p.Prime).ne_zero s)) := by
  let Q := obstruction p (Fact.out : p.Prime).ne_zero s
  have weak : TreeBound s p a (3*a+2) 1 := by
    cases a with
    | zero => exact tree_initial hp s
    | succ t =>
      apply tree_advance hp s t
      apply bounds_of_pure hp s (t+1) _ t (by omega)
      intro k hk
      have z := diagonal_of_coefficients hp s k 1 (fun i _ b hbk dv => by
        obtain ⟨j,rfl⟩ := dv; exact lower b (lt_of_le_of_lt hbk hk) j)
      simpa only [one_mul] using z
  have loc (k : ℕ) : pDvdRat p (3*(a+1))
      ((p:ℚ)^(2*a)*(2*coeff (p^a*k) Q)-treeDiff s p a 0 0 0 0*(AperyLogBlocks.convZ k:ℚ)) := by
    have obs := pDvdRat_mul (prime_power (p:=p) (2*a)) (obstruction_blocks hp s a k)
    rw [show 2*a+(a+3)=3*(a+1) by omega] at obs
    have sc := pDvdRat_sum (s:=range k) (fun b _ => block_scalar hp s a weak b (k-1-b))
    rw [sum_sub_distrib,←mul_sum] at sc
    have eqn : (∑ b ∈ range k,treeDiff s p a 0 0 0 0 *(BN b:ℚ)*BN (k-1-b))=
        treeDiff s p a 0 0 0 0*(AperyLogBlocks.convZ k:ℚ) := by
      simp only [AperyLogBlocks.convZ,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_assoc,mul_sum]
    rw [eqn] at sc
    dsimp only [Q,relativeBlock] at *
    convert pDvdRat_add obs sc using 1
    ring
  let c : ℚ := (AperyLogBlocks.convZ h:ℚ)
  have base := loc 1
  simp [AperyLogBlocks.convZ,BN,sum_range_succ] at base
  have prod := pDvdRat_mul (pDvdRat_of_int_zero p (AperyLogBlocks.convZ h)) base
  rw [Nat.zero_add] at prod
  have z := pDvdRat_sub (loc h) prod
  have den := pDvdRat_div_nat (Fact.out : p.Prime) (pow_pos (Fact.out : p.Prime).pos (2*a))
    (E:=2*a) (by simp) (show 2*a≤3*(a+1) by omega) z
  rw [show 3*(a+1)-2*a=a+3 by omega] at den
  have half := pDvdRat_inv_nat (p:=p) (d:=2) (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)))
  convert pDvdRat_mul half den using 1
  · omega
  · dsimp only [Q]; push_cast
    field_simp [pow_ne_zero (2*a) (show (p:ℚ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
    <;> ring

#print axioms scalar_propagation
end AperyTowerMatrix
