import LegendrePowers
import Mathlib.Data.Nat.Choose.Lucas

namespace LegendrePowers
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

private theorem strip_index {j x k e : ℕ} (hj : 0 < j)
    (hm : p^k ∣ x*j) (hb : padicValNat p j + e ≤ k) : p^e ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  apply (padicValNat_dvd_iff_le hx).mpr
  have hv := (padicValNat_dvd_iff_le (mul_ne_zero hx hj.ne')).mp hm
  rw [padicValNat.mul hx hj.ne'] at hv
  omega

private theorem val_lt {j k : ℕ} (hj : 0 < j) (hlt : j < p^k) :
    padicValNat p j < k := by
  by_contra! hh
  exact hlt.not_ge (Nat.le_of_dvd hj ((padicValNat_dvd_iff_le hj.ne').mpr hh))

private theorem row_mass {n j : ℕ} (hn : 0 < n) (hj : 0 < j) :
    n ∣ n.choose j * j := by
  have eqn := Nat.add_one_mul_choose_eq (n-1) (j-1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hj] at eqn
  exact eqn ▸ dvd_mul_right _ _

theorem shift_factor {k j e : ℕ} (hj : 0 < j) (he : padicValNat p j + e ≤ k) :
    p^e ∣ (p^k-1+j).choose j := by
  have hq : 0 < p^k := pow_pos hp.out.pos _
  apply strip_index hj _ he
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [Nat.choose_succ_right_eq]
  have : p^k-1+(i+1)-i = p^k := by omega
  simp [this]

theorem difference_factor {k j : ℕ} (hj : 0 < j) (hi : j ≤ (p-1)*p^k) :
    (p : ℤ) ∣ h ((p-1)*p^k) j := by
  have hs : 0 < p^k := pow_pos hp.out.pos _
  have hp2 := hp.out.two_le
  unfold h
  by_cases hd : p^k ∣ j
  · obtain ⟨a,rfl⟩ := hd
    have ha : 0 < a := Nat.pos_of_mul_pos_left hj
    have hal : a < p := by
      rw [mul_comm (p-1)] at hi
      exact Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left hi hs) (by omega)
    have eqn : (p-1)*p^k+p^k*a = p^k*(p-1+a) := by ring
    rw [eqn]
    apply dvd_mul_of_dvd_right
    exact_mod_cast (show p ∣ (p^k*(p-1+a)).choose (p^k*a) by
      apply Nat.modEq_zero_iff_dvd.mp
      apply Choose.choose_pow_mul_pow_mul_modEq_choose_nat.trans
      apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
      have ht : p-1+a = (a-1)+p := by omega
      simp [ht, Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt (show a-1<p by omega),
        Nat.choose_eq_zero_of_lt (show a-1<a by omega), Nat.ModEq.refl])
  · apply dvd_mul_of_dvd_left
    have hv : padicValNat p j < k := by
      contrapose! hd
      exact (padicValNat_dvd_iff_le hj.ne').mpr hd
    have hn : 0 < (p-1)*p^k := Nat.mul_pos (by omega) hs
    have hb := strip_index hj (dvd_trans (dvd_mul_left (p^k) (p-1)) (row_mass hn hj))
      (by omega : padicValNat p j + 1 ≤ k)
    simpa using (Int.natCast_dvd_natCast.mpr hb)

@[simp] theorem moment_zero (n : ℕ) : moment n 0 = 1 := by
  simp [moment, coeff, mul_ite]

private theorem coeff_pos_zero (n r : ℕ) : coeff n (r+1) 0 = 0 := by simp [coeff]

theorem B_zero_exponent (n : ℕ) : B n 0 = 1 := by
  simp [B, Ring.choose_zero_ite, moment_zero, ite_mul]

omit hp in
/-- Only degrees strictly below N occur in a surviving product of two
or more positive-degree factors when the total degree is at most N. -/
theorem coeff_bound {n N : ℕ}
    (hh : ∀ j, 0 < j → j < N → (p : ℤ) ∣ h n j) (r j : ℕ)
    (hj : j < N ∨ (2 ≤ r ∧ j ≤ N)) : (p : ℤ)^r ∣ coeff n r j := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [coeff, pow_succ']
    apply Finset.dvd_sum
    intro i hi
    simp only [mem_range] at hi
    by_cases hl : i+1 < N
    · exact mul_dvd_mul (hh _ (by omega) hl) (ih _ (Or.inl (by omega)))
    · have h0 : j-1-i=0 := by omega
      obtain ⟨r,rfl⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
      simp [h0, coeff_pos_zero]

omit hp in
theorem moment_bound {n N r : ℕ} (hn : n ≤ N)
    (hh : ∀ j, 0 < j → j < N → (p : ℤ) ∣ h n j)
    (hr : 2 ≤ r ∨ n < N) : (p : ℤ)^r ∣ moment n r := by
  apply Finset.dvd_sum
  intro j hj
  simp only [mem_range] at hj
  exact dvd_mul_of_dvd_right (coeff_bound hh r j (by omega)) _

theorem power_moments (k r : ℕ) (hr : 2 ≤ r) :
    (p : ℤ)^r ∣ moment (p^k) r := by
  apply moment_bound le_rfl _ (Or.inl hr)
  intro j hj hlt
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hp.out.dvd_choose_pow hj.ne' hlt.ne)) _

theorem shift_moments (k r : ℕ) : (p : ℤ)^r ∣ moment (p^k-1) r := by
  have hq := pow_pos hp.out.pos k
  apply moment_bound (N := p^k) (by omega) _ (Or.inr (by omega))
  intro j hj hlt
  have hv := val_lt hj hlt
  have hb := shift_factor hj (by omega : padicValNat p j+1 ≤ k)
  exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (by simpa using hb)) _

theorem difference_moments (k r : ℕ) :
    (p : ℤ)^r ∣ moment ((p-1)*p^k) r := by
  apply moment_bound (N := (p-1)*p^k+1) (by omega) _ (Or.inr (by omega))
  exact fun _ hj hi => difference_factor hj (by omega)

theorem A364116_fails_at_three :
    ¬ (3 : ℤ)^4 ∣ B 3 3 - (2*3+1) := by rw [A364116_counterexample]; decide

end LegendrePowers

