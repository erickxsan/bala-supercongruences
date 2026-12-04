import Reduction
namespace TheoremB.Symmetric
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (d : R)

private def den : PowerSeries R := (1+X)^4 + C d*(1+X)^2 + 1

private lemma cc_den : constantCoeff (den d : PowerSeries R) = d+2 := by
  simp [den, constantCoeff_X]; ring

private def parameter (h3 : IsUnit (d+2:R)) : PowerSeries R :=
  X*((2+X)*(1+X)*(den d).invOfUnit h3.unit)

private lemma cc_param (h3 : IsUnit (d+2:R)) : constantCoeff (parameter d h3)=0 := by
  simp [parameter,constantCoeff_X]

private lemma linear_param (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) :
    IsUnit (coeff 1 (parameter d h3)) := by
  simpa [parameter,coeff_one_mul,coeff_one_X,constantCoeff_X,constantCoeff_invOfUnit,map_ofNat] using h2.mul h3.unit⁻¹.isUnit

def rootMinusOne (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) : PowerSeries R :=
  (parameter d h3).substInvOfIsUnit (linear_param d h2 h3)

def w (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) : PowerSeries R  := 1+rootMinusOne d h2 h3

def z (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) : PowerSeries R := (w d h2 h3)^2

theorem cc_w (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) :
    constantCoeff (w d h2 h3)=1 := by
  simp [w,rootMinusOne,constantCoeff_substInvOfIsUnit]

theorem cc_z (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) :
    constantCoeff (z d h2 h3)=1 := by simp [z,cc_w]

/-- With s the formal indeterminate, s(z²+z+1)=(z-1)√z. -/
theorem branch (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) :
    X*((z d h2 h3)^2 + C d * z d h2 h3 + 1)=(z d h2 h3-1)*w d h2 h3 := by
  let t := rootMinusOne d h2 h3
  have ht : HasSubst t := HasSubst.substInvOfIsUnit ..
  let g := substAlgHom (R := R) ht (S := R)
  have hg : g (parameter d h3) = X := by
    dsimp only [g]
    rw [coe_substAlgHom]
    exact subst_substInvOfIsUnit_right _ (cc_param d h3) (linear_param d h2 h3)
  have hprod : parameter d h3 * den d = X*(2+X)*(1+X) := by
    unfold parameter
    simp only [mul_assoc,invOfUnit_mul _ _ ((cc_den d).trans h3.unit_spec.symm),mul_one]
  have hh := congrArg g hprod
  simp only [map_mul, hg,den,map_add,map_pow,map_one,map_ofNat,show (substAlgHom ht (C d) : PowerSeries R)=C d by rw [coe_substAlgHom,subst_C]; rfl,substAlgHom_X,g] at hh
  change X*(((1+t)^2)^2+C d*(1+t)^2+1) = ((1+t)^2-1)*(1+t)
  linear_combination hh

theorem linear_z (h2 : IsUnit (2:R)) (h3 : IsUnit (d+2:R)) : coeff 1 (z d h2 h3)=d+2 := by
  have hh := congrArg (coeff 1) (branch d h2 h3)
  simp [coeff_one_mul,cc_z,cc_w] at hh
  linear_combination -hh



theorem symmetry (h2 : IsUnit (2:R)) (hd : IsUnit (d+2)) :
    rescale (-1) (w d h2 hd)*w d h2 hd=1 := by
  let a := w d h2 hd
  let b := rescale (-1) a
  have h : X*(a^4+C d*a^2+1)=(a^2-1)*a := by
    have e : X*((a^2)^2+C d*a^2+1)=(a^2-1)*a := branch d h2 hd
    simpa only [←pow_mul] using e
  have hr := congrArg (rescale (-1:R)) h
  simp only [map_mul,map_pow,map_add,map_sub,map_one,rescale_neg_one_X,show rescale (-1:R) (C d)=C d by ext i; simp [coeff_rescale,coeff_C]; split_ifs with e <;> simp_all] at hr
  change -X*(b^4+C d*b^2+1)=(b^2-1)*b at hr
  let Q := a^3*b^2-a^3+a^2*b^3+(1+C d)*(a^2*b+a*b^2)+a-b^3+b
  have hq : (b*a-1)*Q=0 := by
    dsimp only [Q]
    linear_combination -(b^4+C d*b^2+1)*h-(a^4+C d*a^2+1)*hr
  have ha : constantCoeff a=1 := cc_w d _ _
  have hb : constantCoeff b=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,ha]
  have hu : IsUnit Q := isUnit_iff_constantCoeff.mpr (by
    convert h2.mul hd using 1
    simp [Q,ha,hb]; ring)
  exact sub_eq_zero.mp (hu.mul_right_cancel (hq.trans (zero_mul Q).symm))

end
end TheoremB.Symmetric
