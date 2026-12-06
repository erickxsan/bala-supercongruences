import AperyPrimitive

namespace AperyLagrange
open PowerSeries AperyExpTransport
open scoped PowerSeries

variable (H : ℚ⟦X⟧)

/-- The exponential with a rational parameter. -/
noncomputable def B (t : ℚ) := E (C t * H)

private theorem B_origin (h : H.constantCoeff = 0) (t : ℚ) :
    coeff 0 (B H t) = 1 := E_origin _ (by simp [h])

theorem B_add (h : H.constantCoeff = 0) (t u : ℚ) :
    B H t * B H u = B H (t+u) := by
  simp only [B, map_add, add_mul]
  exact (E_add _ _ (by simp [h]) (by simp [h])).symm

theorem B_zero : B H 0 = 1 := by
  simp [B,E,subst_zero_eq_C_constantCoeff]

theorem B_pow (h : H.constantCoeff = 0) (n : ℕ) :
    E H ^ n = B H n := by
  induction n with
  | zero => simp [B_zero]
  | succ n ih =>
    rw [pow_succ, ih, show E H = B H 1 by simp [B], B_add H h]
    norm_cast

private theorem theta_B (h : H.constantCoeff = 0) (t : ℚ) :
    theta (B H t) = C t * (theta H * B H t) := by
  dsimp only [theta,B,E]
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (by simp [h] : (C t * H).constantCoeff = 0)),
    derivative_exp, (derivative ℚ).leibniz]
  simp only [derivative_C, smul_eq_mul]
  ring

/-- Forward substitution for the parameter m. -/
noncomputable def coord (m : ℚ) : ℚ⟦X⟧ := X * B H (-m)

private theorem valid (m : ℚ) : HasSubst (coord H m) :=
  HasSubst.of_constantCoeff_zero' (by simp [coord])

private noncomputable def jac (m : ℚ) : ℚ⟦X⟧ := 1 - C m * theta H

private theorem jac_coeff (h : H.constantCoeff = 0) (t m : ℚ) (n : ℕ) :
    t * coeff n (B H t * jac H m) = (t-m*n) * coeff n (B H t) := by
  have d := congrArg (coeff n) (theta_B H h t)
  rw [coeff_theta, coeff_C_mul] at d
  rw [jac, mul_sub, mul_one, show B H t * (C m * theta H) = C m * (theta H * B H t) by ring,
    map_sub, coeff_C_mul]
  linear_combination -m * d.symm

/-- Coefficient change of variable. Peeling off the constant term reduces the
remaining coefficient by one because the forward coordinate is X times a unit. -/
theorem transfer (h : H.constantCoeff = 0) (m : ℚ) (n : ℕ) (f : ℚ⟦X⟧) :
    coeff n (f.subst (coord H m) * B H (m*n) * jac H m) = coeff n f := by
  induction n generalizing f with
  | zero =>
    have h0 : (coord H m).constantCoeff = 0 := by simp [coord]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul]
    have hs : PowerSeries.constantCoeff (f.subst (coord H m)) = f.constantCoeff := by
      rw [← coeff_zero_eq_constantCoeff_apply (f.subst (coord H m)), coeff_subst' (valid H m), finsum_eq_single _ 0]
      · simp
      · intro i hi
        rw [coeff_zero_eq_constantCoeff_apply, map_pow, h0, zero_pow hi, smul_zero]
    simp [hs, B_zero, jac, theta, coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    let g := PowerSeries.mk fun i => coeff (i+1) f
    have split : f = X*g + C f.constantCoeff := eq_X_mul_shift_add_const f
    have hc : coeff (n+1) (B H (m*(n+1)) * jac H m) = 0 := by
      by_cases hm : m=0
      · simp [hm,B_zero,jac]
      · have e := jac_coeff H h (m*(n+1)) m (n+1)
        push_cast at e
        rw [sub_self, zero_mul] at e
        exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hm (by positivity))
    have eqB : B H (-m) * B H (m*(n+1)) = B H (m*n) := by rw [B_add H h]; congr 1; ring
    rw [Nat.cast_succ, split, subst_add (valid H m), subst_mul (valid H m), subst_X (valid H m), subst_C]
    change coeff _ (((X*B H (-m)*g.subst (coord H m)) + C f.constantCoeff) * _ * _) = _
    rw [show ((X*B H (-m)*g.subst (coord H m)) + C f.constantCoeff) * B H (m*(n+1)) * jac H m =
        (g.subst (coord H m) * (B H (-m)*B H (m*(n+1))) * jac H m)*X +
        C f.constantCoeff * (B H (m*(n+1))*jac H m) by ring,
      eqB, map_add, coeff_succ_mul_X, ih, coeff_C_mul, hc]
    simp [mul_comm X g]


private theorem coord_linear (h : H.constantCoeff = 0) (m : ℚ) :
    IsUnit (coeff 1 (coord H m)) := by
  change IsUnit (coeff (0+1) (X * B H (-m)))
  rw [coeff_succ_X_mul, B_origin H h]
  exact isUnit_one

/-- Pull the logarithm back along the inverse of X exp(-mH). -/
noncomputable def inverseLog (h : H.constantCoeff = 0) (m : ℚ) : ℚ⟦X⟧ :=
  H.subst ((coord H m).substInvOfIsUnit (coord_linear H h m))

theorem inverseLog_subst (h : H.constantCoeff = 0) (m : ℚ) :
    (inverseLog H h m).subst (coord H m) = H := by
  rw [inverseLog, subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ _) (valid H m),
    subst_substInvOfIsUnit_left _ (by simp [coord]), X_subst]

theorem inverseLog_origin (h : H.constantCoeff = 0) (m : ℚ) :
    (inverseLog H h m).constantCoeff = 0 :=
  constantCoeff_subst_eq_zero (by apply constantCoeff_substInvOfIsUnit) H h

/-- Logarithmic form of Lagrange inversion for the forward coordinate. -/
theorem inverseLog_coeff (h : H.constantCoeff = 0) (m : ℚ) {n : ℕ} (hn : 0 < n) :
    m * n * coeff n (inverseLog H h m) = coeff n (B H (m*n)) := by
  let b := B H (m*n)
  have d := congrArg (coeff n) (theta_B H h (m*n))
  rw [coeff_theta, coeff_C_mul] at d
  have prod := congrArg (coeff n) (theta_mul H b)
  rw [coeff_theta, map_add, show theta b = C (m*n) * (theta H * b) from theta_B H h _,
    show H * (C (m*n) * (theta H * b)) = C (m*n) * (H * theta H * b) by ring,
    coeff_C_mul] at prod
  rw [← transfer H h m n (inverseLog H h m), inverseLog_subst]
  change m * n * coeff n (H*b*jac H m) = coeff n b
  rw [jac, mul_sub, mul_one, show H*b*(C m*theta H) = C m * (H * theta H * b) by ring,
    map_sub, coeff_C_mul]
  change (n:ℚ) * coeff n b = (m*n) * coeff n (theta H*b) at d
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℚ) ≠ 0)
  linear_combination m * n * prod - d

/-- The diagonal exponential of the transformed logarithm advances m by one. -/
theorem step_coeff (h : H.constantCoeff = 0) (m : ℕ) (f : ℚ⟦X⟧)
    (hf : f.constantCoeff = 0) (hs : f.subst (coord H m) = H) {n : ℕ} (hn : 0 < n) :
    ((m:ℚ)+1) * coeff n (E f ^ n) = coeff n (B H (((m:ℚ)+1)*n)) := by
  rw [← transfer H h m n (E f ^ n), subst_pow (valid H m)]
  have he : (E f).subst (coord H m) = E H := by
    rw [E, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf) (valid H m),hs,E]
  rw [he, B_pow H h, B_add H h, show (n:ℚ)+m*n = ((m:ℚ)+1)*n by ring]
  have d := jac_coeff H h (((m:ℚ)+1)*n) m n
  apply mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n:ℚ) ≠ 0)
  linear_combination d

end AperyLagrange
