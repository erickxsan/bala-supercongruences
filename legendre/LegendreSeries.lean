import LegendrePrime
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

namespace LegendrePowers
open Finset
namespace Series
open PowerSeries
abbrev S := PowerSeries ℤ
noncomputable section

/-- Mathlib's shifted Legendre polynomial is P_n(1-2X). -/
def H (n : ℕ) : S := rescale (-1) (Polynomial.shiftedLegendre n : S)

theorem coeff_H (n j : ℕ) : PowerSeries.coeff j (H n) = h n j := by
  rw [H, coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_shiftedLegendre]
  have hs : ((-1:ℤ)^j)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  unfold h
  rw [Nat.choose_symm_add]
  linear_combination (n.choose j : ℤ)*((n+j).choose j : ℤ)*hs

private theorem H_zero (n : ℕ) : constantCoeff (H n-1) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,map_sub,coeff_H]
  simp [h]

private theorem coeff_H_pow (n r j : ℕ) :
    PowerSeries.coeff j ((H n-1)^r) = LegendrePowers.coeff n r j := by
  induction r generalizing j with
  | zero => simp [LegendrePowers.coeff, coeff_one]
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, convolution]
    apply sum_congr rfl
    intro i hi
    rw [ih]
    congr 1
    by_cases hz : i=0
    · subst i
      simpa only [coeff_zero_eq_constantCoeff_apply, U,if_true] using H_zero n
    · simp [U,hz,coeff_H,PowerSeries.coeff_one]

/-- Truncation after any substitution with vanishing constant term,
including multiplication by a fixed prefactor. -/
private theorem coeff_subst_weight (n : ℕ) (a g f : S) (hg : constantCoeff g = 0) :
    PowerSeries.coeff n (a * subst g f) =
      ∑ i ∈ range (n+1), PowerSeries.coeff i f * PowerSeries.coeff n (a*g^i) := by
  let F := substAlgHom (R:=ℤ) (HasSubst.of_constantCoeff_zero' hg)
  let head := ∑ i ∈ range (n+1), C (PowerSeries.coeff i f) * X^i
  have hd : (X : S)^(n+1) ∣ f-head := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    simp only [head,map_sub,map_sum,coeff_C_mul_X_pow,sum_ite_eq,mem_range,if_pos hj,sub_self]
  have hg' : (X : S) ∣ g := X_dvd_iff.mpr hg
  obtain ⟨u,hu⟩ := hd
  have he := congrArg F hu
  change F (f-head) = F (X^(n+1)*u) at he
  rw [map_sub,map_mul,map_pow,show F X = g from substAlgHom_X _] at he
  have ha : (X : S)^(n+1) ∣ a*F f-a*F head := by
    rw [← mul_sub,he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hg' _) _) _
  have hz := X_pow_dvd_iff.mp ha n (by omega)
  rw [map_sub,sub_eq_zero] at hz
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' hg)]
  change PowerSeries.coeff n (a*F f) = _
  rw [hz]
  simp only [head,map_sum,map_mul,map_pow, mul_sum]
  apply sum_congr rfl
  intro i _
  have hC (z:ℤ) : F (C z) = C z := F.commutes z
  rw [hC,show F X = g from substAlgHom_X _,
    show a*(C (PowerSeries.coeff i f)*g^i) = C (PowerSeries.coeff i f)*(a*g^i) by ring,
    coeff_C_mul]

private def signedH (n : ℕ) (t : ℤ) : S := subst (H n-1) (binomialSeries ℤ t)

def unitH (n : ℕ) : Sˣ :=
  { val := H n
    inv := signedH n (-1)
    val_inv := by
      have hs := HasSubst.of_constantCoeff_zero' (H_zero n)
      have eq1 : binomialSeries ℤ (1:ℤ) = (1+X:S) := by
        simpa using binomialSeries_nat (A:=ℤ) (R:=ℤ) 1
      have hh := congrArg (substAlgHom (R:=ℤ) hs) (binomialSeries_add (A:=ℤ) (1:ℤ) (-1))
      simp only [add_neg_cancel,binomialSeries_zero,map_one,map_mul,eq1,map_add,substAlgHom_X] at hh
      simpa [signedH,coe_substAlgHom] using hh.symm
    inv_val := by
      have eq1 : binomialSeries ℤ (1:ℤ) = (1+X:S) := by
        simpa using binomialSeries_nat (A:=ℤ) (R:=ℤ) 1
      have hs := HasSubst.of_constantCoeff_zero' (H_zero n)
      have hh := congrArg (substAlgHom (R:=ℤ) hs) (binomialSeries_add (A:=ℤ) (-1:ℤ) 1)
      simp only [neg_add_cancel,binomialSeries_zero,map_one,map_mul,eq1,map_add,substAlgHom_X] at hh
      simpa [signedH,coe_substAlgHom] using hh.symm }

private theorem unitH_power (n : ℕ) (t : ℤ) : ((unitH n)^t : Sˣ).val = signedH n t := by
  have hs := HasSubst.of_constantCoeff_zero' (H_zero n)
  have nat_eq (j : ℕ) : signedH n (j:ℤ) = (H n)^j := by
    rw [signedH,binomialSeries_nat, ← coe_substAlgHom hs,map_pow,map_add,map_one,substAlgHom_X]
    simp
  rcases Int.eq_nat_or_neg t with ⟨j,rfl|rfl⟩
  · simp [nat_eq,unitH]
  · have hh := congrArg (substAlgHom (R:=ℤ) hs) (binomialSeries_add (A:=ℤ) (j:ℤ) (-(j:ℤ)))
    simp only [add_neg_cancel,binomialSeries_zero,map_one,map_mul] at hh
    rw [coe_substAlgHom] at hh
    change 1 = signedH n j * signedH n (-↑j) at hh
    rw [nat_eq] at hh
    apply (unitH n ^ j).isUnit.mul_left_cancel
    calc
      _ = 1 := by rw [zpow_neg,zpow_natCast,← Units.val_mul,mul_inv_cancel]; rfl
      _ = _ := hh

def geometric : S := (invOneSubPow ℤ 1).val

private theorem geometric_pow (j : ℕ) :
    geometric^j = (invOneSubPow ℤ j).val := by
  induction j with
  | zero => simp [invOneSubPow_zero]
  | succ j ih => rw [pow_succ,ih,invOneSubPow_add]; rfl

private theorem geometric_coeff (n j : ℕ) (hj : j ≤ n) :
    PowerSeries.coeff n (geometric*(X*geometric)^j) = (n.choose j : ℤ) := by
  rw [mul_pow, show geometric*(X^j*geometric^j) = geometric^(j+1)*X^j by ring,
    coeff_mul_X_pow',if_pos hj,geometric_pow,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,
    Nat.add_sub_of_le hj]

/-- Coefficient in the original variable, using rescale for x ↦ εx.
The argument of the shifted polynomial is x/(1-x) before rescaling. -/
def sequence (ε : ℤ) (b n : ℕ) : ℤ :=
  PowerSeries.coeff n (rescale ε (geometric * subst (X*geometric)
    (((unitH n)^(ε*(n+b : ℕ)) : Sˣ).val)))

theorem sequence_eq (ε : ℤ) (b n : ℕ) :
    sequence ε b n = ε^n * B n (ε*(n+b : ℕ)) := by
  rw [sequence,coeff_rescale,unitH_power,coeff_subst_weight _ _ _ _ (by simp)]
  congr 1
  have terms (j : ℕ) (hj : j ∈ range (n+1)) :
      PowerSeries.coeff j (signedH n (ε*↑(n+b))) =
        ∑ r ∈ range (n+1), Ring.choose (ε*↑(n+b)) r * LegendrePowers.coeff n r j := by
    have h := coeff_subst_weight j 1 (H n-1) (binomialSeries ℤ (ε*↑(n+b))) (H_zero n)
    simp only [one_mul, binomialSeries_coeff, zsmul_eq_mul, mul_one, coeff_H_pow] at h
    apply h.trans
    apply sum_subset (range_mono (by have := mem_range.mp hj; omega))
    intro r _ hr
    have hrj : j<r := by simpa using hr
    have hd := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (H_zero n)) r
    have hz := X_pow_dvd_iff.mp hd j hrj
    rw [coeff_H_pow] at hz
    simp [hz]
  unfold B moment
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [terms j hj,geometric_coeff _ _ (by simpa using hj),sum_mul]
  apply sum_congr rfl
  intro r _
  ring

end
end Series
end LegendrePowers