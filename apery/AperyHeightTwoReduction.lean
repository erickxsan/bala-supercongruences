import AperyPrimitiveScalar
namespace AperySecondScalar
open Finset PowerSeries OeisA363986Part23 AperyDiagonal AperyExpTransport AperyBernoulli
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

noncomputable def liftScalar (p : ℕ) [Fact p.Prime] (s : Bool) (h : ℕ) : ℤ :=
  (if s then ((D p).val:ℤ) else -((D p).val:ℤ))*(convolution p h).val

private theorem scalar_congruence (hp : 7≤p) (s : Bool) (h : ℕ) :
    pDvdRat p 1 ((liftScalar p s h:ℚ)-10*(primitiveSum s (p*h):ℚ)) := by
  have eq := primitive_scalar hp s h
  have ev : ((liftScalar p s h-10*primitiveSum s (p*h):ℤ):ZMod p)=0 := by
    cases s <;> simpa [liftScalar,sub_eq_zero] using eq.symm
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ev
  have hh := pDvdRat_of_int _ (show (p:ℤ)^1∣liftScalar p s h-10*primitiveSum s (p*h) by simpa using dvd)
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using hh

/-- The sole remaining local input is the lifted unit-index sum of the logarithm square. -/
theorem height_two_of_log_square (hp : 7≤p) (s : Bool)
    (units : ∀ h, pDvdRat p 2 (15*coeff (p*(p*h)) (unitLog p s^2)-
      (p:ℚ)*bernoulli (p-3)*liftScalar p s h)) (n : ℕ) :
    ∃ z : ℤ, u s (n*p^2)-u s (n*p)=(p:ℚ)^6*z := by
  apply height_two_of_obstruction hp s _ n
  intro h
  let k := p*h
  have H : pDvdRat p 4 (coeff k (primitive p s)) := by
    by_cases hk : k=0
    · simp [hk,primitive,pDvdRat_zero]
    have hv : 1≤padicValNat p k := (padicValNat_dvd_iff_le hk).mp (by simp [k])
    exact pDvdRat_mono (by omega) (primitive_bound hp s k)
  have A := pDvdRat_sub H (primitive_convolution hp s k)
  have c := scalar_congruence hp s h
  have dh := pDvdRat_mul (correction_bound hp) c
  have d := pDvdRat_mul (prime_power (p:=p) 2) (units h)
  have inv (t : ℕ) (ht : 0<t) (ht' : t<p) := pDvdRat_inv_nat ht ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ht ht'))
  have i2 := inv 2 (by decide) (by omega)
  have i3 := inv 3 (by decide) (by omega)
  have i5 := inv 5 (by decide) (by omega)
  have i10 := pDvdRat_mul i2 i5
  have i30 := pDvdRat_mul i10 i3
  have e := pDvdRat_add (pDvdRat_mul i30 d) (pDvdRat_mul i10 dh)
  convert pDvdRat_add A e using 1
  change coeff k (obstruction2 p s)=_
  simp only [obstruction2,sub_mul,one_mul,map_add,map_sub,coeff_C_mul,cart,coeff_mk,correction,k]
  norm_num
  ring

#print axioms height_two_of_log_square
end AperySecondScalar

