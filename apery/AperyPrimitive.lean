import AperyUniform

namespace AperyExpTransport
open PowerSeries AperyDiagonal OeisA363986Part23
open scoped PowerSeries

noncomputable def theta (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * derivative ℚ f
noncomputable def inputSeries (s : Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => if j=0 then 0 else (input s j:ℚ)
noncomputable def primitive (p : ℕ) (s : Bool) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => (((input s (p*j):ℚ)-input s j)/j)/j
noncomputable def cart (p : ℕ) (f : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  PowerSeries.mk fun j => coeff (p*j) f

theorem coeff_theta (f : ℚ⟦X⟧) (j : ℕ) : coeff j (theta f)=(j:ℚ)*coeff j f := by
  cases j with
  | zero => simp [theta]
  | succ j =>
    rw [theta,mul_comm,coeff_succ_mul_X,coeff_derivative]
    push_cast
    ring

theorem theta_mul (a b : ℚ⟦X⟧) : theta (a*b)=theta a*b+a*theta b := by
  simp only [theta,(derivative ℚ).leibniz,smul_eq_mul]
  ring

theorem theta_series (s : Bool) (M : ℕ) :
    theta (series s M) = C (M:ℚ)*inputSeries s*series s M := by
  have ee : theta (exponent s M)=C (M:ℚ)*inputSeries s := by
    ext j
    rw [coeff_theta,coeff_C_mul]
    by_cases h : j=0
    · simp [h,inputSeries]
    · simp [exponent,inputSeries,h]; field_simp
  rw [theta,series,derivative_subst (HasSubst.of_constantCoeff_zero
    (show (exponent s M).constantCoeff=0 by simp [exponent])),derivative_exp]
  change X*(series s M*derivative ℚ (exponent s M))=_
  rw [mul_comm (series s M)]
  rw [← mul_assoc,← ee]
  rfl

theorem integrate_coefficient (s : Bool) (M : ℕ) (H : ℚ⟦X⟧) :
    coeff M (series s M*theta H)=(M:ℚ)*coeff M (series s M*((1-inputSeries s)*H)) := by
  have h := congrArg (coeff M) (theta_mul (series s M) H)
  rw [coeff_theta,map_add,theta_series] at h
  rw [show C (M:ℚ)*inputSeries s*series s M*H = C (M:ℚ)*(series s M*(inputSeries s*H)) by ring,
    coeff_C_mul] at h
  rw [sub_mul,one_mul,mul_sub,map_sub]
  linarith

theorem cart_product (p : ℕ) (pn : p≠0) (M : ℕ) (A B : ℚ⟦X⟧) :
    coeff (p*M) (expand p pn A*B)=coeff M (A*cart p B) := by
  have zero : coeff (p*M) (expand p pn A*(B-expand p pn (cart p B)))=0 := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : p∣k
    · obtain ⟨i,rfl⟩ := hk
      rw [← Nat.mul_sub,map_sub,coeff_expand_mul]
      simp [cart]
    · rw [coeff_expand_of_not_dvd _ _ _ hk,zero_mul]
  rwa [mul_sub,map_sub,← map_mul,coeff_expand_mul,sub_eq_zero] at zero

variable {p : ℕ} [Fact p.Prime]

theorem primitive_bound (hp : 7≤p) (s : Bool) (k : ℕ) :
    pDvdRat p (3+padicValNat p k) (coeff k (primitive p s)) := by
  by_cases hk : k=0
  · simp [hk,primitive,pDvdRat_zero]
  have h := pDvdRat_div_nat (Fact.out : p.Prime) (Nat.pos_of_ne_zero hk) (le_refl (padicValNat p k))
    (show padicValNat p k ≤ 3+2*padicValNat p k by omega) (AperySigned.normalized_inputs_extra hp s k)
  simpa [primitive,show 3+2*padicValNat p k-padicValNat p k=3+padicValNat p k by omega] using h

omit [Fact p.Prime] in
theorem delta_split (s : Bool) (M : ℕ) (pn : p≠0) :
    delta s p M pn=C ((p:ℚ)*M)*unitLog p s +
      expand p pn (C (M:ℚ)*theta (primitive p s)) := by
  ext k
  by_cases hk : p∣k
  · obtain ⟨j,rfl⟩ := hk
    rw [delta_on_multiples,map_add,coeff_C_mul,coeff_expand_mul,coeff_C_mul,coeff_theta]
    simp only [unitLog,primitive,coeff_mk,dvd_mul_right,if_true,mul_zero,zero_add]
    by_cases hj : j=0
    · simp [hj]
    · have hj' : (j:ℚ)≠0 := by exact_mod_cast hj
      field_simp
  · rw [delta_on_units _ _ _ _ pn hk,map_add,coeff_expand_of_not_dvd _ _ _ hk,coeff_C_mul]
    simp [unitLog,hk,Nat.cast_mul]; ring

#print axioms integrate_coefficient
#print axioms delta_split
#print axioms primitive_bound
end AperyExpTransport

