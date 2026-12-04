import AperyTowerTreeInduction
import AperyTowerEquivalence

namespace AperyTowerMatrix
open Finset Matrix Fractions AperyTowerPair AperyDiagonal AperyExpTransport AperyTowerTransport
open AperyTowerPure PowerSeries OeisA363986Part23 AperyBernoulli
open scoped PowerSeries

variable {p : ℕ} [Fact p.Prime]
private noncomputable abbrev Q (p : ℕ) [Fact p.Prime] (s : Bool) :=
  obstruction p (Fact.out : p.Prime).ne_zero s

theorem origin_scaled (s : Bool) (a : ℕ) :
    treeDiff s p a 0 0 0 0=(p:ℚ)^(2*a)*relativeBlock s p a 0 0 := by
  have orig (e : ℕ) : tree s p e 0 0 0 0=(p:ℚ)^(2*e)*blockSum s (p^e) 0 0 := by
    simpa [form,dotProduct,Matrix.mulVec,Fin.sum_univ_two,orbit,AperyReflection.BN] using tree_orbit (p:=p) s e 0 0
  rw [treeDiff,Matrix.sub_apply,orig,orig,relativeBlock,show 2*(a+1)=2*a+2 by omega,pow_add]
  ring

private theorem origin_of_coefficient (hp : 7≤p) (s : Bool) (a : ℕ)
    (test : pDvdRat p (a+3) (coeff (p^a) (Q p s))) :
    pDvdRat p (3*(a+1)) (treeDiff s p a 0 0 0 0) := by
  have z := obstruction_blocks hp s a 1
  simp only [mul_one,sum_range_one,Nat.sub_self,Nat.zero_sub] at z
  have h := pDvdRat_sub (pDvdRat_add test test) z
  rw [←two_mul,sub_sub_cancel] at h
  rw [origin_scaled]
  exact pDvdRat_mono (by omega : 3*(a+1)≤2*a+(a+3)) (pDvdRat_mul (prime_power (p:=p) (2*a)) h)

theorem orbit_pair (hp : 7≤p) (a n : ℕ) (i : Fin 2) :
    Paired p (3*(a+1)) 0 (orbit (p^a*n) i) (orbit (p^(a+1)*n) i) := by
  refine ⟨?_,by simpa only [Nat.zero_add] using orbit_gain hp a n i⟩
  fin_cases i
  · exact pDvdRat_of_int_zero p (AperyReflection.BN (p^a*n):ℤ)
  · change pDvdRat p 0 (if p^a*n=0 then 0 else (AperyReflection.BN (p^a*n-1):ℚ))
    split_ifs
    · exact pDvdRat_zero ..
    · exact pDvdRat_of_int_zero p (AperyReflection.BN (p^a*n-1):ℤ)

theorem block_of_tree_bound (hp : 7≤p) (s : Bool) (a : ℕ)
    (strong : TreeBound s p a (3*(a+1)) 0) (b d : ℕ) :
    pDvdRat p (a+3) (relativeBlock s p a b d) := by
  let k := 3*(a+1)
  have pd : PairedM p k 0 (tree s p a b d) (tree s p (a+1) b d) := by
    intro i j
    have low := tree_pair hp s a (r:=0) (b:=b) (B:=b) (d:=d) (D:=d) (by simp) (by simp)
    exact ⟨pDvdRat_mono (by decide : 0≤2) (low i j).1,by simpa only [Nat.zero_add,k,treeDiff,Matrix.sub_apply] using
      (strong 0 b d b d (by simp) (by simp) i j).1⟩
  have pair : Paired p k 0
      (form (tree s p a b d) (orbit (p^a*b)) (orbit (p^a*d)))
      (form (tree s p (a+1) b d) (orbit (p^(a+1)*b)) (orbit (p^(a+1)*d))) := by
    unfold form dotProduct
    apply paired_sum
    intro i _
    exact paired_mul (orbit_pair hp a b i) (paired_sum (S:=univ) (fun j _ => paired_mul (pd i j) (orbit_pair hp a d j)))
  have z := pair.2
  rw [tree_orbit,tree_orbit,show 2*(a+1)=2*a+2 by omega,pow_add (p:ℚ) (2*a) 2] at z
  have dz := pDvdRat_div_nat (Fact.out : p.Prime) (pow_pos (Fact.out : p.Prime).pos (2*a))
    (E:=2*a) (by simp) (show 2*a≤0+k by dsimp [k]; omega) z
  convert pDvdRat_mono (by dsimp [k]; omega : a+3≤0+k-2*a) dz using 1
  unfold relativeBlock
  push_cast
  field_simp [pow_ne_zero (2*a) (show (p:ℚ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  <;> ring

theorem coefficient_of_tree_bound (hp : 7≤p) (s : Bool) (a : ℕ)
    (strong : TreeBound s p a (3*(a+1)) 0) {k : ℕ} (dvd : p^a∣k) :
    pDvdRat p (a+3) (coeff k (Q p s)) := by
  obtain ⟨h,rfl⟩ := dvd
  have blocks := pDvdRat_sum (s:=range h) (fun b _ => block_of_tree_bound hp s a strong b (h-1-b))
  have z := pDvdRat_add (obstruction_blocks hp s a h) blocks
  dsimp only [relativeBlock] at z
  rw [sub_add_cancel] at z
  have half := pDvdRat_inv_nat (p:=p) (d:=2) (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)))
  simpa only [Nat.cast_ofNat,Q,Nat.zero_add,←mul_assoc,inv_mul_cancel₀ (by norm_num : (2:ℚ)≠0),one_mul] using pDvdRat_mul half z

theorem bounds_of_pure (hp : 7≤p) (s : Bool) (D : ℕ)
    (tests : ∀ a < D, (p:ℤ)^(3*(a+1))∣(u s (p^(a+1))).num-(u s (p^a)).num)
    (a : ℕ) (ha : a < D) : TreeBound s p a (3*(a+1)) 0 := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have lower (b : ℕ) (lt : b < a) := ih b lt (lt_trans lt ha)
    have weak : TreeBound s p a (3*a+2) 1 := by
      cases a with
      | zero => exact tree_initial hp s
      | succ t => exact tree_advance hp s t (lower t (Nat.lt_succ_self t))
    apply promote_origin s a weak
    apply origin_of_coefficient hp s a
    apply (pure_iff hp s a _).mp (tests a ha)
    intro k hk b hb dv
    by_cases z : k=0
    · simp [z,obstruction,cart,primitive,delta,exponent,coeff_zero_eq_constantCoeff_apply,pDvdRat_zero]
    have lt : b < a := by
      by_contra!
      have e : b=a := by omega
      exact (Nat.not_le_of_lt hk) (e ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv)
    exact coefficient_of_tree_bound hp s b (lower b lt) dv

/-- All finite heights propagate from their pure tests with no auxiliary
hypothesis on the bilinear blocks. -/
theorem all_of_pure (hp : 7≤p) (s : Bool) (D : ℕ)
    (tests : ∀ a < D, (p:ℤ)^(3*(a+1))∣(u s (p^(a+1))).num-(u s (p^a)).num) :
    ∀ a < D, ∀ n, (p:ℤ)^(3*(a+1))∣(u s (n*p^(a+1))).num-(u s (n*p^a)).num := by
  have bounds := bounds_of_pure hp s D tests
  exact fun a ha n => diagonal_of_coefficients hp s a n
    (fun _ _ b hb dv => coefficient_of_tree_bound hp s b (bounds b (lt_of_le_of_lt hb ha)) dv)

#print axioms all_of_pure
end AperyTowerMatrix
