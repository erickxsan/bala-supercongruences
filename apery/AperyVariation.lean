import AperyJet
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

namespace AperyVariation
open PowerSeries
open scoped PowerSeries

variable {K : Type*} [Field K]

def rising {R : Type*} [CommRing R] (x : R) (n : ℕ) := ∏ j ∈ Finset.range n, (x+j)

/-- The terminating deformation (7), using (-n)_k / k! = (-1)^k * choose n k. -/
noncomputable def Y (w : K) (n : ℕ) : K⟦X⟧ :=
  let a := qa (C w) X
  let b := qb (C w) X
  let d := qd (C w) X
  let e := qe (C w) X
  (-1)^n * (rising (1+a) n * rising (1+b) n) *
    (rising (1+a-d) n * rising (1+b-e) n)⁻¹ *
    ∑ k ∈ Finset.range (n+1), (-1)^k * (n.choose k : K⟦X⟧) *
      (rising ((n : K⟦X⟧)+1+a) k * rising ((n : K⟦X⟧)+1+b) k) * (rising (1+d) k * rising (1+e) k)⁻¹

noncomputable def Z (w : K) (n : ℕ) : K := coeff 4 (Y w n)

@[simp] theorem Y_zero (w : K) : Y w 0 = 1 := by
  simp [Y,rising]

@[simp] theorem Z_zero (w : K) : Z w 0 = 0 := by simp [Z]

private theorem Y_one_clear (w : K) :
    denominator (C w) X * Y w 1 = numerator (C w) X := by
  let a := qa (C w) X
  let b := qb (C w) X
  let d := qd (C w) X
  let e := qe (C w) X
  let P := (1+a-d)*(1+b-e)
  let D := (1+d)*(1+e)
  have hP : P.constantCoeff ≠ 0 := by simp [P,a,b,d,e,qa,qb,qd,qe]
  have hD : D.constantCoeff ≠ 0 := by simp [D,d,e,qa,qb,qd,qe]
  have h1 := PowerSeries.mul_inv_cancel P hP
  have h2 := PowerSeries.mul_inv_cancel D hD
  have val : Y w 1 = -(1+a)*(1+b)*P⁻¹*(1-(2+a)*(2+b)*D⁻¹) := by
    simp [Y, rising, Finset.sum_range_succ, P,D,a,b,d,e,sub_eq_add_neg]
    ring
  rw [val]
  change (1+a-d)*(1+b-e)*(1+d)*(1+e)*_ = ((2+a)*(2+b)-D)*(1+a)*(1+b)
  rw [show (1+a-d)*(1+b-e)*(1+d)*(1+e) = P*D by dsimp [P,D]; ring]
  linear_combination (norm := ring) (1+a)*(1+b)*(-D+(2+a)*(2+b)*(D*D⁻¹))*h1 +
    (1+a)*(1+b)*(2+a)*(2+b)*h2

theorem coeff_Y_one (w : K) (hw : phi w = 0) (k : ℕ) (hk : k < 5) :
    coeff k (Y w 1) = coeff k (jet (C w) X) := by
  have hphi : phi (C w) = (0 : K⟦X⟧) := by
    simpa only [phi,map_add,map_pow,map_one,map_zero] using congrArg (C (R:=K)) hw
  obtain ⟨h,hh⟩ := jet_identity (C w) (X : K⟦X⟧) hphi
  let D := denominator (C w) (X : K⟦X⟧)
  have hd : D.constantCoeff ≠ 0 := by simp [D,denominator,qa,qb,qd,qe]
  have hc := Y_one_clear w
  change D * Y w 1 = _ at hc
  change _ - D * _ = _ at hh
  rw [← hc,← mul_sub] at hh
  have hdiff : Y w 1 - jet (C w) X = X^5*(D⁻¹*h) := by
    calc
      _ = (D⁻¹*D)*(Y w 1 - jet (C w) X) := by rw [PowerSeries.inv_mul_cancel D hd,one_mul]
      _ = _ := by rw [mul_assoc,hh]; ring
  have he := congrArg (coeff k) hdiff
  rw [map_sub,coeff_X_pow_mul',if_neg (by omega)] at he
  exact sub_eq_zero.mp he

theorem initial_coefficients (w : K) (hw : phi w = 0) :
    coeff 0 (Y w 1) = 3 ∧ coeff 1 (Y w 1) = 0 ∧ Z w 1 = 35*(w^2+w^3)-20 := by
  have hj : jet (C w) (X : K⟦X⟧) =
      C (3 : K) + C (5*(w^2+w^3)-10)*X^2 + C (45+30*(w^2+w^3))*X^3 +
      C (35*(w^2+w^3)-20)*X^4 := by norm_num [jet, map_ofNat]
  simp only [Z,coeff_Y_one w hw 0 (by decide),coeff_Y_one w hw 1 (by decide),
    coeff_Y_one w hw 4 (by decide),hj,(coeff 0).map_add,(coeff 1).map_add,(coeff 4).map_add,coeff_C_mul_X_pow,coeff_C]
  norm_num

#print axioms initial_coefficients
end AperyVariation

