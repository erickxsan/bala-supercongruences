import LegendreShiftTwo
namespace LegendrePowers
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

private abbrev D (p : ℕ) := p*(p-1)

private theorem off_weight {j : ℕ} (hd : ¬p ∣ j) : (p:ℤ) ∣ row (D p) j := by
  apply Int.natCast_dvd_natCast.mpr
  apply Nat.modEq_zero_iff_dvd.mp
  apply Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
  have hn := (fun h => hd (Nat.dvd_of_mod_eq_zero h) : j%p ≠ 0)
  simp [D, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn), Nat.ModEq.refl]

private theorem small_weight {j : ℕ} (hj : 0<j) (hlt : j<p) :
    row (D p) j ≡ ((p-1 : ℕ):ℤ)*row p j [ZMOD (p:ℤ)^2] := by
  have hp2 := hp.out.two_le
  have hD : 0<D p := Nat.mul_pos hp.out.pos (by omega)
  have eq1 : D p-1 = p*(p-2)+(p-1) := by
    have h1 : p-1=(p-2)+1 := by omega
    unfold D
    nth_rw 1 [h1]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=D p-1) (k:=j-1)
  rw [eq1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega : j-1<p), Nat.choose_zero_right, Nat.mul_one] at hh
  rw [← eq1, ← Int.natCast_modEq_iff] at hh
  have rel (n : ℕ) (hn : 0<n) : (n:ℤ)*row (n-1) (j-1) = row n j * j := by
    have h := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hj] at h
    unfold row
    exact_mod_cast h
  have h1 := rel (D p) hD
  have h2 := rel p hp.out.pos
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hh
  have hc : IsCoprime (p:ℤ) (j:ℤ) := Nat.isCoprime_iff_coprime.mpr
    (hp.out.coprime_iff_not_dvd.mpr (fun d => hlt.not_ge (Nat.le_of_dvd hj d)))
  apply Int.modEq_iff_dvd.mpr
  apply hc.pow_left.dvd_of_dvd_mul_left
  use ((p-1:ℕ):ℤ)*u
  simp only [D, Nat.cast_mul] at h1
  change row (p-1) (j-1) - row (D p-1) (j-1) = _ at hu
  linear_combination h1 - ((p-1:ℕ):ℤ)*h2 + (p:ℤ)*((p-1:ℕ):ℤ)*hu

private theorem extra_digit (j : ℕ) :
    ((D p+j).choose j : ℤ) ≡ (((p-1+j/p).choose (j/p)) : ℤ) [ZMOD (p:ℤ)] := by
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=D p+j) (k:=j)
  simpa [D, Nat.mul_add_mod_self_left, Nat.mul_add_div hp.out.pos, Nat.choose_self] using
    (Int.natCast_modEq_iff.mpr hh)

private theorem small_U {j : ℕ} (hj : 0<j) (hlt : j<p) :
    U (D p) j ≡ ((p-1:ℕ):ℤ)*row p j [ZMOD (p:ℤ)^2] := by
  have he := extra_digit (p:=p) j
  rw [Nat.div_eq_of_lt hlt, Nat.choose_zero_right, Nat.cast_one] at he
  have hd := hp.out.dvd_choose_self hj.ne' hlt
  obtain ⟨u,hu⟩ := Int.natCast_dvd_natCast.mpr hd
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp he
  unfold U
  rw [if_neg hj.ne']
  change row (D p) j * _ ≡ _ [ZMOD _]
  apply ((small_weight hj hlt).mul_right _).trans
  apply Int.modEq_iff_dvd.mpr
  use ((p-1:ℕ):ℤ)*u*v
  unfold row
  rw [hu]
  linear_combination ((p-1:ℕ):ℤ)*((p:ℤ)*u)*hv

private theorem big_U {j : ℕ} (hj : p ≤ j) (hle : j ≤ D p) (hd : ¬p ∣ j) :
    (p:ℤ)^2 ∣ U (D p) j := by
  have hp2 := hp.out.two_le
  have ha : 0 < j/p := Nat.div_pos hj hp.out.pos
  have hb : j/p < p := by
    apply (Nat.div_lt_iff_lt_mul hp.out.pos).mpr
    exact lt_of_le_of_lt hle (by unfold D; apply Nat.mul_lt_mul_of_pos_left _ hp.out.pos; omega)
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p-1+j/p) (k:=j/p)
  have ht : p-1+j/p = (j/p-1)+p := by omega
  have hz : (p-1+j/p).choose (j/p) ≡ 0 [MOD p] := by
    apply hh.trans
    simp [ht, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show j/p-1<p by omega),
      Nat.choose_eq_zero_of_lt (show j/p-1<j/p by omega), Nat.ModEq.refl]
  have hf := (extra_digit (p:=p) j).trans (Int.natCast_modEq_iff.mpr hz)
  simp only [U, if_neg (by omega : j≠0), h, pow_two]
  exact mul_dvd_mul (off_weight hd) (Int.modEq_zero_iff_dvd.mp hf)

private theorem mod_pair {i j : ℕ} (hi : 0 < i) (hj : 0<j) (hi' : i<p) (hj' : j<p) :
    U (D p) i * U (D p) j ≡ ((p-1:ℕ):ℤ)^2 * (row p i * row p j) [ZMOD (p:ℤ)^3] := by
  have hd : (p:ℤ) ∣ U (D p) j := by
    simpa [U, hj.ne', D, mul_comm p (p-1)] using
      difference_factor (p:=p) (k:=1) hj (by
        rw [pow_one,mul_comm]
        exact hj'.le.trans (Nat.le_mul_of_pos_right _ (by have := hp.out.two_le; omega)) )
  convert pair_congr (small_U hi hi') (small_U hj hj')
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hp.out.dvd_choose_self hi.ne' hi')) _) hd using 1 <;> ring

private theorem D_size : p ≤ D p := by
  have := hp.out.two_le
  exact Nat.le_mul_of_pos_right _ (by omega)

private theorem D_dvd {j : ℕ} (hj : j ≤ D p) : (p:ℤ) ∣ U (D p) j := by
  by_cases hz : j=0
  · simp [hz,U]
  have he : (p-1)*p^1 = D p := by simp [D,mul_comm]
  have hh := difference_factor (p:=p) (k:=1) (Nat.pos_of_ne_zero hz) (he ▸ hj)
  rw [he] at hh
  simpa [U,hz] using hh

private theorem interior_sq (hp5 : 5 ≤ p) :
    (∑ i ∈ Ico 1 p, row p i ^ 2) ≡ 0 [ZMOD (p:ℤ)^3] := by
  apply interior_sum hp5
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  simpa [row] using pair_term h1 h2 1 (by simp)

private theorem D_coeff_one (hp5 : 5 ≤ p) (i : ℕ) :
    coeff (D p) 1 (p*i) ≡ coeff (p-1) 1 i [ZMOD (p:ℤ)^3] := by
  simpa only [coeff_one, U, D] using U_scale hp5 (p-1) i

private theorem D_coeff_two (hp5 : 5 ≤ p) {j : ℕ} (hj : j≤p-1) :
    coeff (D p) 2 (p*j) ≡ coeff (p-1) 2 j [ZMOD (p:ℤ)^3] := by
  have hs := D_size (p:=p)
  by_cases he : j=1
  · subst j
    simp only [mul_one]
    rw [convolution, sum_range_succ, ← sum_range_add_sum_Ico _ hp.out.one_le]
    simp only [coeff_one, Nat.sub_self, if_true, mul_zero, add_zero]
    have hh : (∑ i ∈ Ico 1 p, U (D p) i*(if p-i=0 then 0 else h (D p) (p-i))) ≡
        ∑ i ∈ Ico 1 p, ((p-1:ℕ):ℤ)^2 * row p i^2 [ZMOD (p:ℤ)^3] := by
      apply Int.ModEq.sum
      intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      have h3 : 0<p-i := by omega
      simpa [U,h3.ne',(by omega : i≠0),row,Nat.choose_symm h2.le,pow_two] using mod_pair h1 h3 h2 (by omega)
    rw [← mul_sum] at hh
    simpa [U,coeff,sum_range_succ] using hh.trans ((interior_sq hp5).mul_left (((p-1:ℕ):ℤ)^2))
  · rw [convolution,convolution]
    apply sum_grid
    · intro i hi
      rw [← Nat.mul_sub]
      exact (U_scale hp5 _ _).mul (D_coeff_one hp5 _)
    · intro i hi hd
      have hiD : p*j ≤ D p := Nat.mul_le_mul_left _ hj
      have hd' : ¬p ∣ p*j-i := fun h' => hd ((Nat.dvd_sub_iff_right hi (dvd_mul_right p j)).mp h')
      change U (D p) i * coeff (D p) 1 (p*j-i) ≡ 0 [ZMOD _]
      rw [coeff_one]
      change U (D p) i * U (D p) (p*j-i) ≡ 0 [ZMOD _]
      apply Int.modEq_zero_iff_dvd.mpr
      by_cases hl : p ≤ i
      · rw [pow_succ]
        exact mul_dvd_mul (big_U hl (by omega) hd) (D_dvd (by omega))
      · have hl' : p ≤ p*j-i := by
          by_cases h0 : j=0
          · simp [h0] at hi; simp [hi] at hd
          have h2 : 2≤j := by omega
          have ht := Nat.mul_le_mul_left p h2
          omega
        rw [pow_succ']
        exact mul_dvd_mul (D_dvd (by omega)) (big_U hl' (by omega) hd')

private theorem D_second (hp5 : 5 ≤ p) :
    moment (D p) 2 ≡ moment (p-1) 2 [ZMOD (p:ℤ)^3] := by
  apply sum_grid
  · intro i hi
    exact (choose_scale hp5 _ i).mul (D_coeff_two hp5 hi)
  · intro i hi hd
    apply Int.modEq_zero_iff_dvd.mpr
    rw [pow_succ']
    apply mul_dvd_mul (off_weight hd)
    change i ≤ D p at hi
    apply coeff_bound (N:=D p+1) _ _ _ (Or.inl (by omega))
    intro b hb hlt
    simpa [U,hb.ne'] using (D_dvd (p:=p) (j:=b) (by omega))

private theorem D_first (hp5 : 5 ≤ p) :
    moment (D p) 1 ≡ moment (p-1) 1 [ZMOD (p:ℤ)^3] := by
  let f := fun i => row (D p) i * coeff (D p) 1 i
  let g := fun i => ((p-1:ℕ):ℤ)^2 * row p i^2
  let spike := fun i => if i∈Ico 1 p then g i else 0
  have hsum : (∑ i ∈ range (D p+1), spike i) ≡ 0 [ZMOD (p:ℤ)^3] := by
    have hs : Ico 1 p ⊆ range (D p+1) := fun i hi =>
      mem_range.mpr (by have := (mem_Ico.mp hi).2; have := D_size (p:=p); omega)
    rw [← sum_subset hs (f:=spike) (fun i _ hi => by simp only [spike,if_neg hi])]
    rw [sum_congr rfl (g:=g) (fun i hi => by simp only [spike,if_pos hi])]
    simpa [g, ← mul_sum] using (interior_sq hp5).mul_left (((p-1:ℕ):ℤ)^2)
  have hh : (∑ i ∈ range (D p+1), (f i-spike i)) ≡ moment (p-1) 1 [ZMOD (p:ℤ)^3] := by
    apply sum_grid
    · intro i _
      have hn : p*i ∉ Ico 1 p := by
        intro h
        have h1 := (mem_Ico.mp h).1
        exact (mem_Ico.mp h).2.not_ge (Nat.le_of_dvd h1 (dvd_mul_right _ _))
      simpa only [f,spike,if_neg hn,sub_zero,row] using (choose_scale hp5 (p-1) i).mul (D_coeff_one hp5 i)
    · intro i hi hd
      have hi0 : i≠0 := fun he => hd (he ▸ dvd_zero _)
      by_cases hl : i<p
      · have hm : i∈Ico 1 p := mem_Ico.mpr ⟨by omega,hl⟩
        have hp' := Int.natCast_dvd_natCast.mpr (hp.out.dvd_choose_self hi0 hl)
        have hpair := pair_congr (small_weight (Nat.pos_of_ne_zero hi0) hl)
          (small_U (Nat.pos_of_ne_zero hi0) hl)
          (dvd_mul_of_dvd_right hp' _) (D_dvd hi)
        have hfg : f i ≡ g i [ZMOD (p:ℤ)^3] := by
          convert hpair using 1 <;> simp [f,g,U,coeff_one,hi0] <;> ring
        simpa only [spike,if_pos hm,sub_self] using hfg.sub (Int.ModEq.refl (n:=(p:ℤ)^3) (g i))
      · have hn : i∉Ico 1 p := fun h => hl (mem_Ico.mp h).2
        simp only [spike, if_neg hn, sub_zero]
        apply Int.modEq_zero_iff_dvd.mpr
        rw [pow_succ']
        apply mul_dvd_mul (off_weight hd)
        simpa [U,coeff_one] using big_U (by omega) hi hd
  rw [sum_sub_distrib] at hh
  simpa [f,moment,row] using hh.add hsum

theorem difference_exponent (hp5 : 5 ≤ p) (k : ℕ) (t : ℤ) :
    (p:ℤ)^(3+padicValInt p t) ∣ B ((p-1)*p^k) t - 1 := by
  have step (r : ℕ) (hr : r=1 ∨ r=2) : moment ((p-1)*p^k) r ≡ moment (p-1) r [ZMOD (p:ℤ)^3] := by
    induction k with
    | zero => simp [Int.ModEq.refl]
    | succ k ih =>
      rw [pow_succ' p k, mul_left_comm]
      cases k with
      | zero =>
        simp only [pow_zero,mul_one]
        rcases hr with rfl|rfl
        · exact D_first hp5
        · exact D_second hp5
      | succ k =>
        exact (moment_descent_square hp5 (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) r).trans ih
  have hb := shift_first_closed (k:=1) (hp.out.odd_of_ne_two (by omega))
  have hC := choose_scale hp5 2 1
  simp only [pow_one,mul_one,Nat.choose_one_right,mul_comm p 2] at hb hC
  have h1 : moment (p-1) 1 ≡ 0 [ZMOD (p:ℤ)^3] := hb.trans (by
    simpa using (hC.sub (Int.ModEq.refl (n:=(p:ℤ)^3) 2)).mul_left (-2))
  have h2 : (p:ℤ)^3 ∣ moment (p-1) 2 := by
    have h := shift_second_zero hp5 0
    simpa using Int.modEq_zero_iff_dvd.mp h
  have hs : p-1 ≤ (p-1)*p^k := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
  simpa using of_moments (n:=(p-1)*p^k) hp5 (by omega) 0 t (moment_zero _)
    (by simpa using Int.modEq_zero_iff_dvd.mp ((step 1 (Or.inl rfl)).trans h1))
    (Int.modEq_zero_iff_dvd.mp ((step 2 (Or.inr rfl)).trans (Int.modEq_zero_iff_dvd.mpr h2)))
    (fun r _ _ => difference_moments _ r)
end LegendrePowers