import AperyHeightTwo

namespace AperyTowerGain
open Finset PowerSeries AperyReflection AperyDiagonal AperyExpTransport AperyBernoulli OeisA363986Part23
open AperyLogBlocks AperySecondScalar
open scoped PowerSeries
variable {p : ℕ} [Fact p.Prime]

private theorem conv_cast (k : ℕ) : (convZ k:ZMod p)=AperySecondScalar.convolution p k := by
  simp [convZ,AperySecondScalar.convolution,AperyReflection.b]

theorem log_square_digit (hp : 7≤p) (s : Bool) (h : ℕ) :
    pDvdRat p 2 (15*coeff (p*(p*h)) (unitLog p s^2)-
      (p:ℚ)*bernoulli (p-3)*liftScalar p s h) := by
  have lift := liftedT_congruence hp
  let E := convZ (p*h)
  let l := liftScalar p s h
  have castEq : ((sign s*E-l:ℤ):ZMod p)=0 := by
    cases s <;> simp [E,l,sign,liftScalar,conv_cast,convolution_lucas hp]
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp castEq
  have cut := pDvdRat_of_int (sign s*E-l) (show (p:ℤ)^1∣sign s*E-l by simpa using dv)
  have hβ := bernoulli_integral (k:=p-3) (by omega : p-3+1<p)
  have lift1 := pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) 1) hβ) cut
  have inv := pDvdRat_inv_nat (p:=p) (by decide : 0<5) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have square := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p 3) inv) (square_blocks hp s h)
  have adjust := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p (sign s*E)) inv) lift
  convert pDvdRat_add (pDvdRat_sub square adjust) lift1 using 1
  dsimp only [E,l]; push_cast; ring

private theorem scalar_congruence (hp : 7≤p) (s : Bool) (h : ℕ) :
    pDvdRat p 1 ((liftScalar p s h:ℚ)-10*(primitiveSum s (p*h):ℚ)) := by
  have eq := primitive_scalar hp s h
  have ev : ((liftScalar p s h-10*primitiveSum s (p*h):ℤ):ZMod p)=0 := by
    cases s <;> simpa [liftScalar,sub_eq_zero] using eq.symm
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ev
  have hh := pDvdRat_of_int _ (show (p:ℤ)^1∣liftScalar p s h-10*primitiveSum s (p*h) by simpa using dvd)
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat] using hh

theorem obstruction_digit (hp : 7≤p) (s : Bool) (h : ℕ) :
    pDvdRat p 4 (coeff (p*h) (obstruction2 p s)) := by
  let k := p*h
  have H : pDvdRat p 4 (coeff k (primitive p s)) := by
    by_cases hk : k=0
    · simp [hk,primitive,pDvdRat_zero]
    have hv : 1≤padicValNat p k := (padicValNat_dvd_iff_le hk).mp (by simp [k])
    exact pDvdRat_mono (by omega) (primitive_bound hp s k)
  have A := pDvdRat_sub H (primitive_convolution hp s k)
  have c := scalar_congruence hp s h
  have dh := pDvdRat_mul (correction_bound hp) c
  have d := pDvdRat_mul (prime_power (p:=p) 2) (log_square_digit hp s h)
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

private theorem prime_series_unit (s : Bool) (M i : ℕ) (hm : p∣M) (hi : ¬p∣i) :
    pDvdRat p 1 (coeff i (series s M)) := by
  let I := integral_at_prime (p:=p) s M (AperyGauss.gauss_input s)
  have hM : pDvdRat p 1 (M:ℚ) := pDvdRat_of_int (M:ℤ) (by simpa only [pow_one] using (show (p:ℤ)∣(M:ℤ) by exact_mod_cast hm))
  have hi' : i≠0 := fun e => hi (e ▸ dvd_zero _)
  have hint : bounded p 0 (inputSeries s) := by
    intro j
    by_cases hj : j=0
    · simp [inputSeries,hj,pDvdRat_zero]
    · simpa [inputSeries,hj] using pDvdRat_of_int_zero p (input s j:ℤ)
  have h := scale_series hM (product_bound hint I) i
  have e := congrArg (coeff i) (theta_series s M)
  rw [coeff_theta,mul_assoc] at e
  rw [←e] at h
  have inv := pDvdRat_inv_nat (Nat.pos_of_ne_zero hi') ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hi)
  have hh := pDvdRat_mul inv h
  have neq : (i:ℚ)≠0 := by exact_mod_cast hi'
  simpa [← mul_assoc,neq] using hh

/-- The second uniform digit at every height r=a+1≥2.
At height three this gives divisibility by p⁸. -/
theorem all_heights_two_extra (hp : 7≤p) (s : Bool) (n a : ℕ) (ha : 1≤a) :
    (p:ℤ)^(2*a+4) ∣ (u s (n*p^(a+1))).num-(u s (n*p^a)).num := by
  let M := n*p^a
  have hm : p^a∣M := dvd_mul_left _ _
  have hM : p∣M := dvd_trans (by simpa using pow_dvd_pow p ha) hm
  let A := series s M
  let Q := obstruction2 p s
  have special : pDvdRat p 4 (coeff M (A*Q)) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply pDvdRat_sum
    intro i hi
    have hi' : i≤M := by have := Finset.mem_range.mp hi; omega
    by_cases h : p∣M-i
    · obtain ⟨j,e⟩ := h
      rw [e]
      exact pDvdRat_mul (integral_at_prime (p:=p) s M (AperyGauss.gauss_input s) i) (obstruction_digit hp s j)
    · have hu : ¬p∣i := fun h' => h (Nat.dvd_sub hM h')
      exact pDvdRat_mul (prime_series_unit s M i hM hu) (obstruction2_bound hp s (M-i))
  have tr := quadratic_transport hp s M a hm
  rw [min_eq_right (by omega)] at tr
  have m1 := pDvdRat_of_int (M:ℤ) (show (p:ℤ)^a∣(M:ℤ) by exact_mod_cast hm)
  have bound := pDvdRat_add tr (pDvdRat_mul (pDvdRat_pow m1 2) special)
  have dv : pDvdRat p (2*a+4) (u s (p*M)-u s M) := by
    simpa [A,Q,Nat.mul_comm] using bound
  rw [show n*p^(a+1)=p*M by dsimp [M]; rw [pow_succ]; ring]
  apply int_dvd_of_pDvdRat
  simpa only [Int.cast_sub,u_integer] using dv

#print axioms obstruction_digit
#print axioms all_heights_two_extra
end AperyTowerGain
