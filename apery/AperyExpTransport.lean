import AperyDiagonal
import Mathlib.RingTheory.PowerSeries.Expand

namespace AperyExpTransport
open AperyDiagonal PowerSeries
open scoped PowerSeries

noncomputable def E (f : ℚ⟦X⟧) : ℚ⟦X⟧ := (PowerSeries.exp ℚ).subst f

theorem E_origin (f : ℚ⟦X⟧) (hf : f.constantCoeff=0) : coeff 0 (E f)=1 := by
  rw [E,coeff_subst' (HasSubst.of_constantCoeff_zero hf),finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro i hi
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,hf,zero_pow hi,smul_zero]

private theorem E_derivative (f : ℚ⟦X⟧) (hf : f.constantCoeff=0) :
    derivative ℚ (E f) = derivative ℚ f*E f := by
  rw [E,derivative_subst (HasSubst.of_constantCoeff_zero hf),derivative_exp,mul_comm]

private theorem unique_solution (y z h : ℚ⟦X⟧) (h0 : coeff 0 y=coeff 0 z)
    (hy : derivative ℚ y=h*y) (hz : derivative ℚ z=h*z) : y=z := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      apply mul_right_cancel₀ (show (n+1 : ℚ) ≠ 0 by positivity)
      have l := congrArg (coeff n) hy
      have r := congrArg (coeff n) hz
      rw [coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at l r
      rw [l,r]
      apply Finset.sum_congr rfl; intro i _
      rw [ih (n-i) (by omega)]

theorem E_add (f g : ℚ⟦X⟧) (hf : f.constantCoeff=0) (hg : g.constantCoeff=0) :
    E (f+g)=E f*E g := by
  have hfg : (f+g).constantCoeff=0 := by simp [hf,hg]
  apply unique_solution _ _ (derivative ℚ (f+g))
  · rw [E_origin _ hfg,coeff_zero_eq_constantCoeff_apply,map_mul,← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply,E_origin _ hf,E_origin _ hg,mul_one]
  · exact E_derivative _ hfg
  · rw [(derivative ℚ).leibniz,E_derivative _ hf,E_derivative _ hg,map_add]
    simp only [smul_eq_mul]; ring

noncomputable def delta (s : Bool) (p M : ℕ) (hp : p≠0) : ℚ⟦X⟧ :=
  exponent s (p*M)-expand p hp (exponent s M)

theorem diagonal_difference (s : Bool) (p M : ℕ) (hp : p≠0) :
    u s (p*M)-u s M =
    coeff (p*M) (expand p hp (series s M)*(E (delta s p M hp)-1)) := by
  have he (t : ℕ) : (exponent s t).constantCoeff=0 := by simp [exponent]
  have hd : (delta s p M hp).constantCoeff=0 := by simp [delta,he]
  have eexp : expand p hp (series s M)=E (expand p hp (exponent s M)) := by
    exact expand_subst p hp (HasSubst.of_constantCoeff_zero (he M)) (PowerSeries.exp ℚ)
  have es : series s (p*M)=expand p hp (series s M)*E (delta s p M hp) := by
    rw [eexp,← E_add _ _ (by simp [he]) hd]
    simp only [delta,add_sub_cancel,series,E]
  rw [mul_sub,mul_one,← es,map_sub,coeff_expand_mul,u,u]

theorem delta_on_multiples (s : Bool) (p M k : ℕ) (hp : p≠0) :
    coeff (p*k) (delta s p M hp) = (M : ℚ)*(input s (p*k)- (input s k : ℚ))/k := by
  rw [delta,map_sub,coeff_expand_mul]
  simp only [exponent,coeff_mk,Nat.cast_mul]
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  by_cases hk : k=0
  · simp [hk]
  · have h' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    field_simp

theorem delta_on_units (s : Bool) (p M k : ℕ) (hp : p≠0) (hk : ¬p∣k) :
    coeff k (delta s p M hp) = (p*M : ℕ)*(input s k : ℚ)/k := by
  rw [delta,map_sub,coeff_expand_of_not_dvd _ _ _ hk,sub_zero,exponent,coeff_mk]

#print axioms diagonal_difference
end AperyExpTransport
