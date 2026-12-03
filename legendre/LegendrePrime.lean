import LegendreDescent
import Blocks

namespace LegendrePowers
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private theorem last_digit (i : ℕ) (hi : i < p) :
    ((p-1).choose i : ZMod p)^2 = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have rel := Nat.choose_succ_right_eq (p-1) i
    have h := congrArg (fun x : ℕ => (x : ZMod p)) rel
    have hi' : i ≤ p-1 := by omega
    have hp1 : 1 ≤ p := hp.out.one_le
    push_cast [Nat.cast_sub hi', Nat.cast_sub hp1] at h
    have hz : ((i+1 : ℕ) : ZMod p) ≠ 0 :=
      fun hh => hi.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hh))
    push_cast at hz
    have eqn : ((p-1).choose (i+1) : ZMod p) = -((p-1).choose i : ZMod p) := by
      apply mul_right_cancel₀ hz
      rw [ZMod.natCast_self] at h
      linear_combination h
    rw [eqn, neg_sq, ih (by omega)]

theorem extra (j : ℕ) (hj : j < p) : ((p+j).choose j : ZMod p) = 1 := by
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p+j) (k:=j)
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj] at hh
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hh |>.trans (by simp)

private def kernelVal (p j : ℕ) : ℤ := (A363983Half.kernel p j).val

private theorem kernel_sum (hp5 : 5 ≤ p) :
    (p : ℤ) ∣ ∑ j ∈ Ico 1 p, kernelVal p j := by
  have h := A363983Half.complete_zero hp.out hp5 (t:=1) (by decide)
  have hs : A361712.unitRange p p = Ico 1 p := by
    apply filter_eq_self.mpr
    intro j hj hd
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    exact h2.not_ge (Nat.le_of_dvd h1 hd)
  rw [pow_one] at h
  rw [hs] at h
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa [kernelVal, A363983Half.kernel] using h

private theorem quotient_square {j : ℕ} (hj : 0 < j) (hlt : j < p)
    (u : ℕ) (hu : p.choose j = p*u) :
    (u : ZMod p)^2 = A363983Half.kernel p j := by
  have rel := Nat.add_one_mul_choose_eq (p-1) (j-1)
  rw [Nat.sub_add_cancel hp.out.one_le, Nat.sub_add_cancel hj, hu, Nat.mul_assoc] at rel
  have eqn := Nat.eq_of_mul_eq_mul_left hp.out.pos rel
  have hs := last_digit (p:=p) (j-1) (by omega)
  rw [eqn, Nat.cast_mul, mul_pow] at hs
  have hz : (j : ZMod p) ≠ 0 := fun hh => hlt.not_ge
    (Nat.le_of_dvd hj ((ZMod.natCast_eq_zero_iff _ _).mp hh))
  unfold A363983Half.kernel
  field_simp
  exact hs

theorem pair_term {j : ℕ} (hj : 0 < j) (hlt : j < p) (a : ℤ)
    (ha : (a : ZMod p) = 1) :
    (p.choose j : ℤ)^2 * a ≡ (p : ℤ)^2 * kernelVal p j [ZMOD (p : ℤ)^3] := by
  obtain ⟨u,hu⟩ := hp.out.dvd_choose_self hj.ne' hlt
  have hc : (u : ℤ)^2 * a ≡ kernelVal p j [ZMOD (p : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa [kernelVal, ha] using quotient_square hj hlt u hu
  rw [hu, Nat.cast_mul, mul_pow, mul_assoc, pow_succ]
  exact hc.mul_left'

theorem interior_sum (hp5 : 5 ≤ p) (f : ℕ → ℤ)
    (hf : ∀ j ∈ Ico 1 p, f j ≡ (p : ℤ)^2*kernelVal p j [ZMOD (p : ℤ)^3]) :
    (∑ j ∈ Ico 1 p, f j) ≡ 0 [ZMOD (p : ℤ)^3] := by
  apply (Int.ModEq.sum hf).trans
  rw [← mul_sum, pow_succ]
  apply Int.modEq_zero_iff_dvd.mpr
  exact mul_dvd_mul_left _ (kernel_sum hp5)

theorem coeff_one (n j : ℕ) : coeff n 1 j = if j=0 then 0 else h n j := by
  cases j with
  | zero => simp [coeff]
  | succ j =>
    simp only [coeff, mul_ite, mul_one, mul_zero, Nat.succ_sub_one, Nat.sub_eq_zero_iff_le]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne
      have hlt := mem_range.mp hi
      simp [show ¬ j ≤ i by omega]
    · simp

private theorem first_prime (hp5 : 5 ≤ p) :
    moment p 1 ≡ 2 [ZMOD (p : ℤ)^3] := by
  have hi := interior_sum hp5 (fun j => (p.choose j : ℤ) * coeff p 1 j) (by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    rw [coeff_one, if_neg (by omega), h]
    simpa only [pow_two, mul_assoc] using pair_term h1 h2 ((p+j).choose j) (by simpa using extra j h2))
  have he := choose_scale hp5 2 1
  simp only [mul_one, mul_two, Nat.choose_one_right] at he
  rw [moment, sum_range_succ, ← sum_range_add_sum_Ico _ hp.out.one_le]
  simpa [coeff_one, hp.out.ne_zero, h] using hi.add he

private theorem second_end (hp5 : 5 ≤ p) :
    coeff p 2 p ≡ 0 [ZMOD (p : ℤ)^3] := by
  have hi := interior_sum hp5 (fun j => h p j * h p (p-j)) (by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_Ico.mp hj
    have hlt : p-j < p := by omega
    have hh := pair_term h1 h2 (((p+j).choose j : ℤ) * ((p+(p-j)).choose (p-j) : ℤ)) (by simp [extra j h2, extra _ hlt])
    unfold h
    rw [Nat.choose_symm h2.le]
    convert hh using 1 <;> ring)
  rw [coeff]
  have eqn := sum_Ico_add' (fun j => h p j * coeff p 1 (p-j)) 0 p 1
  simp only [Nat.zero_add, Nat.Ico_zero_eq_range, Nat.sub_sub, add_comm 1] at *
  rw [eqn, sum_Ico_succ_top hp.out.one_le]
  simp only [Nat.sub_self, coeff_one, if_true, mul_zero, add_zero]
  convert hi using 1
  apply sum_congr rfl
  intro j hj
  rw [if_neg (by have := (mem_Ico.mp hj).2; omega)]

private theorem second_prime (hp5 : 5 ≤ p) :
    moment p 2 ≡ 0 [ZMOD (p : ℤ)^3] := by
  rw [moment, sum_range_succ]
  have hh : (∑ j ∈ range p, (p.choose j : ℤ) * coeff p 2 j) ≡ 0 [ZMOD (p : ℤ)^3] := by
    apply Int.modEq_zero_iff_dvd.mpr
    apply Finset.dvd_sum
    intro j hj
    have hlt := mem_range.mp hj
    by_cases hz : j = 0
    · simp [hz, coeff]
    have hd := hp.out.dvd_choose_self hz hlt
    have hc : (p : ℤ)^2 ∣ coeff p 2 j := by
      rw [coeff]
      apply Finset.dvd_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [coeff_one]
      split_ifs with he
      · simp
      · rw [pow_two]
        apply mul_dvd_mul <;> apply dvd_mul_of_dvd_left <;>
          apply Int.natCast_dvd_natCast.mpr <;> apply hp.out.dvd_choose_self <;> omega
    rw [show (3:ℕ) = 1+2 by decide, pow_add, pow_one]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hd) hc
  simpa using hh.add (second_end hp5)

theorem power_moment_scale (hp5 : 5 ≤ p) (k r : ℕ) :
    moment (p^(k+1)) r ≡ moment p r [ZMOD (p : ℤ)^3] := by
  induction k with
  | zero => simp [Int.ModEq.refl]
  | succ k ih =>
    rw [pow_succ' p (k+1)]
    exact (moment_descent_square hp5 (dvd_pow_self _ (by omega)) r).trans ih

theorem power_exponent (hp5 : 5 ≤ p) (k : ℕ) (t : ℤ) :
    (p : ℤ)^(3+padicValInt p t) ∣ B (p^(k+1)) t - (1+2*t) := by
  have hsize : p ≤ p^(k+1) := by simpa using Nat.pow_le_pow_right hp.out.pos (by omega : 1 ≤ k+1)
  apply of_moments hp5 (by omega) _ _ (moment_zero _)
  · exact Int.modEq_iff_dvd.mp ((power_moment_scale hp5 k 1).trans (first_prime hp5)).symm
  · exact Int.modEq_zero_iff_dvd.mp ((power_moment_scale hp5 k 2).trans (second_prime hp5))
  · exact fun r hr _ => power_moments _ _ (by omega)

end LegendrePowers