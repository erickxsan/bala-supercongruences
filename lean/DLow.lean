import D
namespace OMA.S_oeis_a363984
open Finset Whipple OeisA363986Part23 A363983
noncomputable section

lemma Interior.reflect {q L i c : ℕ} (hi : Interior q L i) (hs : i < q*c) :
    Interior q (c-(L+1)) (q*c-i) := by
  obtain ⟨hl,hu⟩ := hi
  have hc : L+1 ≤ c := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show c≤L by omega)
    nlinarith
  have eq := Nat.sub_add_cancel hc
  have h := congrArg (fun n : ℕ => n*q) eq
  simp only [Nat.add_mul,Nat.one_mul] at h
  constructor <;> rw [Nat.mul_comm q c] at * <;> simp only [Nat.add_mul,Nat.one_mul] at * <;> omega

def lowWeight (z : ℤ) (j i : ℕ) : ℤ :=
  P (-z) (i-1)*P (-z) (i+j-1)*P z (j-i)*P z (j-i-1)

lemma low_units {p r s j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p)
    (hs : 1≤ s) (hsr : s≤r) (hz : (p:ℤ)^r∣z) (hj0 : 0<j)
    (hj : padicValNat p j=s) :
    pDvdRat p (3*r) (∑ i ∈ (range j).filter (fun i => ¬p∣i), lowTerm z j i) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsj : p^s∣j := hj ▸ pow_padicValNat_dvd
  have hpj := (pow_dvd_pow p hs).trans hsj
  simp only [pow_one] at hpj
  have hzs := (pow_dvd_pow (p:ℤ) hsr).trans hz
  have hf := frac_unit_cancel hp hp5 hs hsj (lowWeight z j) (fun i => i+j) (by
    intro i _ hi
    refine ⟨fun h => hi (by simpa using Nat.dvd_sub h hpj),?_⟩
    simpa using (show (p:ℤ)^s∣(j:ℤ) by exact_mod_cast hsj)) (by
    intro t _ hts L i k hij hkj hi hk
    have hI : Interior (p^t) (L/2) i := half_to_block hi.1 hi.2
    have hK : Interior (p^t) (L/2) k := half_to_block hk.1 hk.2
    obtain ⟨c,hc⟩ := (pow_dvd_pow p hts).trans hsj
    rw [hc] at hij hkj
    have ha := P_variation hp hts (dvd_neg.mpr hzs) (by decide : 1≤1) hI hK
    have hb := P_variation hp hts (dvd_neg.mpr hzs) (by decide : 1≤1) (hI.translate c) (hK.translate c)
    have hd := P_variation hp hts hzs (by decide : 1≤1) (hI.reflect hij) (hK.reflect hkj)
    have he := P_variation hp hts hzs (by decide : 0≤1) (hI.reflect hij) (hK.reflect hkj)
    simpa only [lowWeight,←hc,Nat.sub_zero] using (((ha.mul hb).mul he).mul hd))
  have hzq := pDvdRat_of_int _ hz
  have hcoef := pDvdRat_mul (pDvdRat_div_nat hp hj0 hj.le hsr hzq)
    (pDvdRat_mul (pDvdRat_mul hzq hzq) (pDvdRat_of_int_zero p (P z j)))
  have h := pDvdRat_mul hcoef hf
  rw [show r-s+(r+r+0)+s=3*r by omega] at h
  convert h using 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi0 : 0 < i := Nat.pos_of_ne_zero (fun e => (mem_filter.mp hi).2 (e ▸ dvd_zero _))
  have e1 := congrArg (fun n : ℤ => (n:ℚ)) (E_mass_identity z hi0)
  have e2 := congrArg (fun n : ℤ => (n:ℚ)) (E_mass_identity z (by omega : 0 < i+j))
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg] at e1 e2
  simp only [lowTerm,lowWeight,Int.cast_mul]
  have hn : (i:ℚ) ≠ 0 := by positivity
  have hn' : ((i+j:ℕ):ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination ((P z j:ℤ):ℚ)*(z:ℚ)*((E z (i+j):ℤ):ℚ)*((i+j:ℕ):ℚ)*((P z (j-i):ℤ):ℚ)*((P z (j-i-1):ℤ):ℚ)*e1 -
    ((P z j:ℤ):ℚ)*(z:ℚ)^2*((P (-z) (i-1):ℤ):ℚ)*((P z (j-i):ℤ):ℚ)*((P z (j-i-1):ℤ):ℚ)*e2

lemma D_low {p R j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hz0 : z≠0)
    (hz : (p:ℤ)^R∣z) (hj : 0<j) (hs : padicValNat p j≤R) :
    (p:ℤ)^(3*(R+1))∣row (z*p) (j*p)-row z j := by
  letI : Fact p.Prime := ⟨hp⟩
  have hjp := Nat.mul_pos hj hp.pos
  apply int_dvd_of_pDvdRat
  rw [Int.cast_sub,row_low hjp,row_low hj]
  rw [← sum_filter_add_sum_filter_not _ (fun i => p∣i),
    show j*p=j*p+0 by omega, multiples_sum _ _ _ hp.pos (by decide)]
  simp only [Nat.add_zero]
  rw [add_sub_right_comm,←sum_sub_distrib]
  apply pDvdRat_add
  · apply pDvdRat_sum
    intro i hi
    exact low_scaled hp hp5 hz0 hz hj (mem_range.mp hi) hs
  · apply low_units hp hp5 (s:=padicValNat p j+1) (by omega) (by omega) _ hjp
    · rw [padicValNat.mul hj.ne' hp.ne_zero, padicValNat.self (by omega : 1<p)]
    · rw [pow_succ]; exact mul_dvd_mul hz dvd_rfl

lemma D_all {p R j : ℕ} {z : ℤ} (hp : p.Prime) (hp5 : 5≤p) (hz0 : z≠0)
    (hz : (p:ℤ)^R∣z) : (p:ℤ)^(3*(R+1))∣row (z*p) (j*p)-row z j := by
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hj : j=0
  · simp [hj,row_zero]
  have hj0 := Nat.pos_of_ne_zero hj
  by_cases h : p^R∣j
  · exact D_high hp hp5 hz h hj0
  · exact D_low hp hp5 hz0 hz hj0 (by have := mt (padicValNat_dvd_iff_le hj).mpr h; omega)

#print axioms D_all
end
end OMA.S_oeis_a363984
