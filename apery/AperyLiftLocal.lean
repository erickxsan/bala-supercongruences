import AperyLiftTest

namespace AperyLiftLocal
open AperyReflection OeisA363986Part23 AperyBernoulli Finset
variable {p : ℕ} [Fact p.Prime]

/-- The subring of rational coefficients integral at p used for reducing
finite factorial products before adjoining a fifth root of unity. -/
def localRat (p : ℕ) : Subring ℚ where
  carrier := {x | pDvdRat p 0 x}
  add_mem' := pDvdRat_add
  mul_mem' := pDvdRat_mul
  neg_mem' := pDvdRat_neg
  one_mem' := pDvdRat_of_int_zero p 1
  zero_mem' := pDvdRat_zero p 0

theorem exists_residue {q : ℚ} (h : pDvdRat p 0 q) :
    ∃ x : ModTwo p, AperyResidueTwo.Rep p q x := by
  obtain ⟨a,b,hb,hc,eq⟩ := h
  have hu := (ZMod.isUnit_iff_coprime b (p^2)).mpr (hc.symm.pow_right 2)
  refine ⟨a*(b:ModTwo p)⁻¹,a,b,hb,hc,by simpa using eq,?_⟩
  rw [mul_assoc,mul_comm (b:ModTwo p)⁻¹,ZMod.mul_inv_of_unit _ hu,mul_one]

theorem residue_unique {q : ℚ} {x y : ModTwo p} (hx : AperyResidueTwo.Rep p q x)
    (hy : AperyResidueTwo.Rep p q y) : x=y := by
  obtain ⟨a,b,hb,hc,rfl,ex⟩ := hx
  obtain ⟨c,d,hd,he,eq,ey⟩ := hy
  have hh : a*(d:ℤ)=c*(b:ℤ) := by
    exact_mod_cast (div_eq_div_iff (by positivity : (b:ℚ)≠0) (by positivity : (d:ℚ)≠0)).mp eq
  have ee := congrArg (Int.cast : ℤ → ModTwo p) hh
  simp only [Int.cast_mul,Int.cast_natCast,ex,ey] at ee
  have u := (ZMod.isUnit_iff_coprime b (p^2)).mpr (hc.symm.pow_right 2)
  have v := (ZMod.isUnit_iff_coprime d (p^2)).mpr (he.symm.pow_right 2)
  apply (u.mul v).mul_right_cancel
  linear_combination ee

noncomputable def reduce : localRat p →+* ModTwo p where
  toFun x := (exists_residue x.property).choose
  map_zero' := residue_unique (exists_residue (0:localRat p).property).choose_spec AperyResidueTwo.zero
  map_one' := residue_unique (exists_residue (1:localRat p).property).choose_spec (by simpa using AperyResidueTwo.int (p:=p) 1)
  map_add' x y := residue_unique (exists_residue (x+y).property).choose_spec
    (AperyResidueTwo.add (exists_residue x.property).choose_spec (exists_residue y.property).choose_spec)
  map_mul' x y := residue_unique (exists_residue (x*y).property).choose_spec
    (AperyResidueTwo.mul (exists_residue x.property).choose_spec (exists_residue y.property).choose_spec)

theorem reduce_spec (x : localRat p) : AperyResidueTwo.Rep p (x:ℚ) (reduce x) :=
  (exists_residue x.property).choose_spec

theorem reduce_zero_iff (x : localRat p) : reduce x = 0 ↔ pDvdRat p 2 (x:ℚ) := by
  constructor
  · intro h
    exact AperyResidueTwo.from_zero (h ▸ reduce_spec x)
  · rintro ⟨a,b,hb,hc,eq⟩
    apply residue_unique (reduce_spec x)
    refine ⟨(p:ℤ)^2*a,b,hb,hc,?_,?_⟩
    · push_cast; exact eq
    · push_cast; rw [←Nat.cast_pow,ZMod.natCast_self]; ring

/-- Combining the two harmonic congruences eliminates Bernoulli entirely. -/
theorem harmonic_relation (hp : 7≤p) :
    pDvdRat p 2 (3*powerSum 2 (p-1)-2*(p:ℚ)*doubleSum p) := by
  have a := inverse_square_bernoulli hp
  have b := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p 2) (prime_power (p:=p) 1)) (double_bernoulli hp)
  convert pDvdRat_sub a b using 1 <;> push_cast <;> ring

theorem test_split : AperyLogBlocks.partialSum (p-1) =
    2*AperyLogBlocks.liftedT p+5*powerSum 2 (p-1) := by
  simp only [AperyLogBlocks.partialSum,AperyLogBlocks.liftedT,powerSum,invAt,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

/-- Arithmetic cancellation after extracting the fourth coefficient of the
lifted endpoint. It works in any faithful extension of the residue ring. -/
theorem partialSum_of_boundary_digit (hp : 7≤p) {R : Type*} [CommRing R]
    (f : ModTwo p →+* R) (hf : Function.Injective f) (v : R) (hv : v^2+v-1=0)
    (T H z : localRat p) (hT : (T:ℚ)=AperyLogBlocks.liftedT p)
    (hH : (H:ℚ)=powerSum 2 (p-1)) (hz : (z:ℚ)=doubleSum p)
    (edge : 2*(5*v-5)*f (reduce T) =
      -25*(v+11)*f (reduce H)+200*(p:R)*f (reduce z)) :
    pDvdRat p 2 (AperyLogBlocks.partialSum (p-1)) := by
  have hr : reduce (3*H-2*(p:localRat p)*z)=0 :=
    (reduce_zero_iff (p:=p) (3*H-2*(p:localRat p)*z)).mpr (by
      change pDvdRat p 2 ((localRat p).subtype (3*H-2*(p:localRat p)*z))
      simp only [map_sub,map_mul,map_ofNat,map_natCast,Subring.subtype_apply,hH,hz]
      exact harmonic_relation hp)
  have rel := congrArg f hr
  simp only [map_sub,map_mul,map_ofNat,map_natCast,map_zero] at rel
  have u := (small_unit (p:=p) 5 (by decide) (by omega)).map f
  have five : IsUnit (5 : R) := by
    change IsUnit (f (5:ModTwo p)) at u
    rwa [map_ofNat] at u
  have vunit : IsUnit (v-1) := isUnit_iff_exists_inv.mpr ⟨-2-v,by linear_combination -hv⟩
  have cancel : (5:R)*(v-1)*(2*f (reduce T)+5*f (reduce H))=0 := by
    linear_combination edge - 100*rel
  rw [test_split,←hT,←hH]
  have eq : (localRat p).subtype (2*T+5*H)=2*(T:ℚ)+5*(H:ℚ) := by
    simp only [map_add,map_mul,map_ofNat,Subring.subtype_apply]
  rw [←eq]
  apply (reduce_zero_iff (p:=p) (2*T+5*H)).mp
  apply hf
  simp only [map_add,map_mul,map_ofNat,map_zero]
  apply (five.mul vunit).mul_left_cancel
  simpa only [mul_zero] using cancel

theorem height_two_of_boundary_digit (hp : 7≤p) {R : Type*} [CommRing R]
    (f : ModTwo p →+* R) (hf : Function.Injective f) (v : R) (hv : v^2+v-1=0)
    (T H z : localRat p) (hT : (T:ℚ)=AperyLogBlocks.liftedT p)
    (hH : (H:ℚ)=powerSum 2 (p-1)) (hz : (z:ℚ)=doubleSum p)
    (edge : 2*(5*v-5)*f (reduce T) =
      -25*(v+11)*f (reduce H)+200*(p:R)*f (reduce z))
    (s : Bool) (n : ℕ) :
    (p:ℤ)^6 ∣ (AperyDiagonal.u s (n*p^2)).num-(AperyDiagonal.u s (n*p)).num :=
  AperyLogBlocks.height_two_test hp (partialSum_of_boundary_digit hp f hf v hv T H z hT hH hz edge) s n

#print axioms reduce_zero_iff
#print axioms height_two_of_boundary_digit
end AperyLiftLocal
