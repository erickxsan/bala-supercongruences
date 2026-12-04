import Framing

namespace TheoremB
open PowerSeries A372214.Framing A372214.Cyclotomic
noncomputable section

abbrev S := PowerSeries ℤ
def unitOne (f : S) (h : constantCoeff f = 1) : Sˣ :=
  (isUnit_iff_constantCoeff.mpr (h ▸ isUnit_one) : IsUnit f).unit

@[simp] theorem unitOne_val (f : S) (h) : (unitOne f h : S) = f := rfl

def den : Sˣ := unitOne (1-X) (by simp)
def num (c : ℤ) : Sˣ := unitOne (1+C c*X) (by simp)
def R (c : ℤ) : Sˣ := num c * den⁻¹

theorem R_spec (c : ℤ) : (R c : S)*(1-X) = 1+C c*X := by
  change (↑(num c) * ↑den⁻¹ : S) * ↑den = ↑(num c)
  simp [mul_assoc]

@[simp] theorem R_cc (c : ℤ) : constantCoeff (R c : S) = 1 := by
  simpa using congrArg constantCoeff (R_spec c)

def phi (c : ℤ) : Sˣ := unitOne ((R c : S)-X) (by simp)
def Xc (c : ℤ) : S := param (phi c)
def K (c : ℤ) : S := 1-ld (phi c)
def G (c : ℤ) : Sˣ := framed (R c)
def z (c : ℤ) : Sˣ := Units.map (out (phi c)).toMonoidHom (R c)
def a (c m : ℤ) (N : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (N+1), coeff j ((G c ^ (m*N) : Sˣ) : S)

theorem phi_spec (c : ℤ) : (phi c : S)*(1-X) = 1+C (c-1)*X+X^2 := by
  change ((R c : S)-X)*(1-X)=_
  rw [sub_mul,R_spec,map_sub,map_one]; ring

theorem Xc_spec (c : ℤ) : Xc c*(1+C (c-1)*X+X^2) = X*(1-X) := by
  rw [←phi_spec,←mul_assoc]; exact congrArg (· * (1-X)) (param_mul (phi c))

theorem K_spec (c : ℤ) : K c * Xc c = X * derivative ℤ (Xc c) := by
  have hv := (has_ld (phi c)).inv
  change theta (↑(phi c)⁻¹ : S) = -ld (phi c)*_ at hv
  rw [←theta_deriv]
  simp only [K,Xc,param,theta_mul,theta_X,hv]; ring

@[simp] theorem K_cc (c : ℤ) : constantCoeff (K c) = 1 := by
  rw [K,map_sub,map_one,ld,map_mul,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp

theorem G_equation (c : ℤ) : (G c : S) = 1+C c*X*(G c : S)+X*(G c : S)^2 := by
  apply into_inj (R c)
  have hC : into (R c) (C c) = C c := by rw [into,A372214.Framing.sub_apply,subst_C]; rfl
  simp only [G,val_framed,into_out,map_add,map_one,map_pow,map_mul,hC,into_X]
  have hx := param_mul (R c)
  linear_combination R_spec c - (C c + (R c : S))*hx

theorem G_unique (c : ℤ) (F : S) (h : F=1+C c*X*F+X*F^2) : F=(G c : S) := by
  have hu : IsUnit (1-X*(C c+F+(G c:S))) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hu.mul_right_cancel
  linear_combination h - G_equation c

end
end TheoremB
