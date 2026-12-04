import AperyTowerObstruction

namespace AperyTowerPair
open Finset PowerSeries AperyDiagonal AperyExpTransport AperyTowerTransport OeisA363986Part23
open scoped PowerSeries

def c (s : Bool) (j : ℕ) : ℚ := if j=0 then 0 else (input s j:ℚ)
def slope (p : ℕ) (s : Bool) (j : ℕ) : ℚ := (c s (p*j)-c s j)/j
def curv (p : ℕ) (s : Bool) (j : ℕ) : ℚ := slope p s j/j

def symTerm (p : ℕ) (s : Bool) (j l : ℕ) : ℚ :=
  slope p s j*slope p s l-curv p s j*c s l-c s j*curv p s l

noncomputable def unitSum (p : ℕ) (s : Bool) (M : ℕ) : ℚ :=
  coeff (p*M) (unitLog p s^2)

/-- At distinct scales this kernel contains just the difference of the two products
of input values. Both endpoints have zero contribution. -/
def jump (p : ℕ) (s : Bool) (j l : ℕ) : ℚ :=
  (c s (p*j)*c s (p*l)-c s j*c s l)/j/l

variable {p : ℕ} [Fact p.Prime]

theorem primitive_eq (s : Bool) (j : ℕ) : coeff j (primitive p s)=curv p s j := by
  by_cases hj : j=0
  · simp [hj,curv,slope,primitive]
  · simp [curv,slope,c,primitive,hj,mul_ne_zero (Fact.out : p.Prime).ne_zero hj]

theorem theta_primitive_eq (s : Bool) (j : ℕ) :
    coeff j (theta (primitive p s))=slope p s j := by
  rw [coeff_theta,primitive_eq,curv]
  by_cases hj : j=0
  · simp [hj,slope]
  · field_simp [show (j:ℚ)≠0 by exact_mod_cast hj]

theorem slope_bound (hp : 7 ≤ p) (s : Bool) (j : ℕ) :
    pDvdRat p (3+2*padicValNat p j) (slope p s j) := by
  by_cases hj : j=0
  · simp [hj,slope,pDvdRat_zero]
  · simpa [slope,c,hj,mul_ne_zero (Fact.out : p.Prime).ne_zero hj] using AperySigned.normalized_inputs_extra hp s j

theorem curv_bound (hp : 7 ≤ p) (s : Bool) (j : ℕ) :
    pDvdRat p (3+padicValNat p j) (curv p s j) := by
  rw [←primitive_eq]; exact primitive_bound hp s j

omit [Fact p.Prime] in
theorem c_integral (s : Bool) (j : ℕ) : pDvdRat p 0 (c s j) := by
  by_cases z : j=0
  · simp [c,z,pDvdRat_zero]
  · simpa only [c,if_neg z,Int.cast_natCast] using pDvdRat_of_int_zero p (input s j:ℤ)

/-- The linear convolution is symmetrized by exchanging the two coordinates of
the antidiagonal. This equality is exact before any p-adic estimates. -/
theorem twice_obstruction (s : Bool) (M : ℕ) :
    2*coeff M (obstruction p (Fact.out : p.Prime).ne_zero s) =
      2*curv p s M+(p:ℚ)^2*unitSum p s M+
      ∑ v ∈ antidiagonal M, symTerm p s v.1 v.2 := by
  simp only [obstruction_split,obstruction2,sub_mul,one_mul,map_add,map_sub,
    coeff_C_mul,cart,coeff_mk,unitSum]
  rw [pow_two (theta _),coeff_mul,coeff_mul]
  have swap : (∑ v ∈ antidiagonal M, curv p s v.1*c s v.2)=
      ∑ v ∈ antidiagonal M, c s v.1*curv p s v.2 := by
    simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using
      (Finset.Nat.sum_antidiagonal_swap (n:=M) (f:=fun v => c s v.1*curv p s v.2))
  simp only [primitive_eq,theta_primitive_eq,inputSeries,coeff_mk,symTerm,sum_sub_distrib,swap]
  simp only [c]
  ring

/-- Complementary offsets below the cutoff have equal p-adic valuation. -/
theorem complementary_val {a M j l : ℕ} (hm : p^a∣M) (sum : j+l=M)
    (hj : j ≠ 0) (hl : l ≠ 0) (low : ¬ p^a∣j) :
    padicValNat p l=padicValNat p j ∧ padicValNat p j<a := by
  let b := padicValNat p j
  have lt : b<a := lt_of_not_ge (fun e => low ((padicValNat_dvd_iff_le hj).mpr e))
  have hM : p^(b+1) ∣ j+l := sum ▸ dvd_trans (pow_dvd_pow p lt) hm
  have hjb : p^b∣j := pow_padicValNat_dvd
  have hlb : p^b∣l := (Nat.dvd_add_iff_right hjb).mpr
    (dvd_trans (pow_dvd_pow p (Nat.le_succ b)) hM)
  have top : ¬p^(b+1)∣l := fun h =>
    (show ¬p^(b+1)∣j from fun k => by have := (padicValNat_dvd_iff_le hj).mp k; omega)
      ((Nat.dvd_add_iff_left h).mpr hM)
  exact ⟨Nat.le_antisymm (by by_contra! e; exact top ((padicValNat_dvd_iff_le hl).mpr e))
    ((padicValNat_dvd_iff_le hl).mp hlb),lt⟩

private theorem mixed_error (hp : 7 ≤ p) (s : Bool) {a M j l : ℕ} (hm : p^a∣M)
    (hl : 0<l) (eqv : padicValNat p l=padicValNat p j) :
    pDvdRat p (a+3) ((M:ℚ)*c s l*(curv p s j/l)) := by
  have dv := pDvdRat_div_nat (Fact.out : p.Prime) hl eqv.le
    (show padicValNat p j ≤ 3+padicValNat p j by omega) (curv_bound hp s j)
  have m := pDvdRat_of_int (M:ℤ) (by exact_mod_cast hm : (p:ℤ)^a∣(M:ℤ))
  simpa only [Nat.add_sub_cancel,Nat.add_zero,Int.cast_natCast] using pDvdRat_mul (pDvdRat_mul m (c_integral s l)) dv

theorem symTerm_congr (hp : 7 ≤ p) (s : Bool) {a M j l : ℕ} (hm : p^a∣M) (sum : j+l=M) :
    pDvdRat p (a+3) (symTerm p s j l-(if p^a∣j then 0 else jump p s j l)) := by
  by_cases zj : j=0
  · simp [zj,symTerm,curv,slope,c,pDvdRat_zero]
  by_cases zl : l=0
  · simp [zl,symTerm,curv,slope,c,jump,pDvdRat_zero]
  have cut : p^a∣j+l := sum ▸ hm
  by_cases high : p^a∣j
  · have hl := (Nat.dvd_add_iff_right high).mpr cut
    have jv := (padicValNat_dvd_iff_le zj).mp high
    have lv := (padicValNat_dvd_iff_le zl).mp hl
    rw [if_pos high,sub_zero,symTerm]
    refine pDvdRat_sub (pDvdRat_sub ?_ ?_) ?_
    · have v := pDvdRat_mul (slope_bound hp s j) (slope_bound hp s l)
      apply pDvdRat_mono _ v
      omega
    · have v := pDvdRat_mul (curv_bound hp s j) (c_integral (p:=p) s l)
      apply pDvdRat_mono _ v
      omega
    · have v := pDvdRat_mul (c_integral (p:=p) s j) (curv_bound hp s l)
      apply pDvdRat_mono _ v
      omega
  · rw [if_neg high]
    obtain ⟨eqv,_⟩ := complementary_val hm sum zj zl high
    have err := pDvdRat_neg (pDvdRat_add (mixed_error hp s hm (Nat.pos_of_ne_zero zl) eqv)
      (mixed_error hp s hm (Nat.pos_of_ne_zero zj) eqv.symm))
    convert err using 1
    dsimp only [symTerm,jump,curv,slope]
    rw [←sum,Nat.cast_add]
    field_simp [show (j:ℚ)≠0 by exact_mod_cast zj,show (l:ℚ)≠0 by exact_mod_cast zl]
    <;> ring

def multipleSum (p a : ℕ) (s : Bool) (M : ℕ) : ℚ :=
  ∑ v ∈ antidiagonal M, if p^a∣v.1 then 0 else jump p s v.1 v.2

/-- Bilinear expression at arbitrary height. It uses symmetric denominators j*l
and discards the offsets divisible by the whole cutoff p^a. -/
theorem bilinear_obstruction (hp : 7 ≤ p) (s : Bool) {a M : ℕ} (hm : p^a∣M) :
    pDvdRat p (a+3) (2*coeff M (obstruction p (Fact.out : p.Prime).ne_zero s) -
      ((p:ℚ)^2*unitSum p s M+multipleSum p a s M)) := by
  rw [twice_obstruction]
  have hM : pDvdRat p (a+3) (curv p s M) := by
    by_cases z : M=0
    · simp [z,curv,pDvdRat_zero]
    exact pDvdRat_mono (by have := (padicValNat_dvd_iff_le z).mp hm; omega) (curv_bound hp s M)
  have h := pDvdRat_sum (s:=antidiagonal M) (fun v hv =>
    symTerm_congr hp s (j:=v.1) (l:=v.2) hm (by simpa using hv))
  dsimp only [multipleSum]
  rw [sum_sub_distrib] at h
  convert pDvdRat_add (pDvdRat_add hM hM) h using 1
  ring

#print axioms twice_obstruction
#print axioms symTerm_congr
#print axioms bilinear_obstruction
end AperyTowerPair
