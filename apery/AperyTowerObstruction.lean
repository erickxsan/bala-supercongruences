import AperyTowerReduction

namespace AperyTowerTransport
open PowerSeries AperyDiagonal AperyExpTransport OeisA363986Part23
open scoped PowerSeries

/-- In the complete Cartier square the mixed unit/multiple term vanishes
exactly. The term omitted by the height-two obstruction is a square. -/
theorem obstruction_split (p : ℕ) (pn : p ≠ 0) (s : Bool) :
    obstruction p pn s = obstruction2 p s + C (1/2:ℚ)*(theta (primitive p s))^2 := by
  let L := unitLog p s
  let H := theta (primitive p s)
  let T := C (p:ℚ)*L
  have mixed (k : ℕ) : coeff (p*k) (expand p pn H*T) = 0 := by
    have zero : cart p T=0 := by
      ext j
      simp only [cart,T,L,coeff_mk,coeff_C_mul,unitLog,dvd_mul_right,if_true,mul_zero,map_zero]
    rw [cart_product,zero,mul_zero,map_zero]
  have split : delta s p 1 pn = T+expand p pn H := by
    simpa only [Nat.cast_one,mul_one,map_one,one_mul,T,H,L] using delta_split s 1 pn
  ext k
  simp only [obstruction,obstruction2,map_add,coeff_C_mul,cart,coeff_mk,split]
  rw [show (T+expand p pn H)^2=T^2+2*(expand p pn H*T)+(expand p pn H)^2 by ring,
    show T^2=C ((p:ℚ)^2)*L^2 by simp [T,mul_pow],←map_pow]
  simp only [map_add,two_mul,coeff_C_mul,mixed,coeff_expand_mul,H,L]
  ring

variable {p : ℕ} [Fact p.Prime]

/-- Through precision p^6 the second-level and full obstruction
coefficients agree at every degree. -/
theorem obstruction_difference (hp : 7 ≤ p) (s : Bool) :
    bounded p 6 (obstruction p (Fact.out : p.Prime).ne_zero s - obstruction2 p s) := by
  rw [obstruction_split,add_sub_cancel_left]
  have H : bounded p 3 (theta (primitive p s)) := by
    intro j
    rw [coeff_theta]
    exact pDvdRat_mono (show 3 ≤ 0+(3+padicValNat p j) by omega)
      (pDvdRat_mul (pDvdRat_of_int_zero p (j:ℤ)) (primitive_bound hp s j))
  have half := pDvdRat_inv_nat (p:=p) (by decide : 0<2) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  simpa [pow_two,one_div] using scale_series half (product_bound H H)

/-- The full coefficient bounds needed to start the scalar induction
are unconditional at a=0 and a=1. -/
theorem initial_coefficients (hp : 7 ≤ p) (s : Bool) (a h : ℕ) (ha : a ≤ 1) :
    pDvdRat p (a+3) (coeff (p^a*h) (obstruction p (Fact.out : p.Prime).ne_zero s)) := by
  have d := obstruction_difference hp s (p^a*h)
  rw [map_sub] at d
  have base : pDvdRat p (a+3) (coeff (p^a*h) (obstruction2 p s)) := by
    interval_cases a
    · simpa using obstruction2_bound hp s h
    · simpa using AperyTowerGain.obstruction_digit hp s h
  simpa only [sub_add_cancel] using pDvdRat_add (pDvdRat_mono (by omega : a+3 ≤ 6) d) base

/-- At height three all lower coefficients are already controlled. Thus
the pure test is equivalent to a single coefficient of obstruction2
at precision p^5, without any propagation or endpoint hypotheses. -/
theorem height_three_pure_iff (hp : 7 ≤ p) (s : Bool) :
    ((p:ℤ)^9 ∣ (u s (p^3)).num-(u s (p^2)).num) ↔
      pDvdRat p 5 (coeff (p^2) (obstruction2 p s)) := by
  have lower (k : ℕ) (hk : k < p^2) (b : ℕ) (hb : b ≤ 2) (hd : p^b ∣ k) :
      pDvdRat p (b+3) (coeff k (obstruction p (Fact.out : p.Prime).ne_zero s)) := by
    by_cases h : k=0
    · subst k
      simp [obstruction,cart,coeff_zero_eq_constantCoeff_apply,primitive,delta,exponent,pDvdRat_zero]
    have small : b ≤ 1 := by
      by_contra!
      have beq : b=2 := by omega
      exact (Nat.not_le_of_lt hk) (beq ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
    obtain ⟨l,rfl⟩ := hd
    exact initial_coefficients hp s b l small
  rw [AperyTowerPure.pure_iff hp s 2 lower]
  have eqn := pDvdRat_mono (show 5 ≤ 6 by decide) (obstruction_difference hp s (p^2))
  rw [map_sub] at eqn
  constructor
  · intro z
    simpa only [sub_sub_cancel] using pDvdRat_sub z eqn
  · intro z
    simpa only [sub_add_cancel] using pDvdRat_add eqn z

#print axioms height_three_pure_iff
#print axioms obstruction_split
#print axioms obstruction_difference
#print axioms initial_coefficients
end AperyTowerTransport

namespace AperyDiagonal

/-- The cubic diagonal holds unconditionally when the index supplies
enough additional factors of p. At height three this covers every
multiple of p, for both signs. -/
theorem tower_dvd_of_index {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (s : Bool)
    (n r k : ℕ) (hr : 1 ≤ r) (hd : p^k ∣ n) (hk : r ≤ 2+2*k) :
    (p:ℤ)^(3*r) ∣ (u s (n*p^r)).num-(u s (n*p^(r-1))).num := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨t,rfl⟩ := hd
  by_cases z : k+a=0
  · have ka : k=0 := by omega
    have aa : a=0 := by omega
    simpa [ka,aa] using height_one_dvd hp s t
  · have b := AperyTowerGain.all_heights_two_extra hp s t (k+a) (by omega)
    apply dvd_trans (pow_dvd_pow (p:ℤ) (show 3*(a+1) ≤ 2*(k+a)+4 by omega))
    simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_add,mul_assoc,mul_comm,mul_left_comm] using b

#print axioms tower_dvd_of_index
end AperyDiagonal
