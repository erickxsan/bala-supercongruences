import LegendreShiftTwo
namespace LegendrePowers
open Finset Polynomial

private theorem expand81 :
    (X+1 : (ZMod 81)[X])^81 = expand (ZMod 81) 3 ((X+1)^27) := by
  simp only [map_pow, map_add, map_one, expand_X]
  let a := (X^3+1 : (ZMod 81)[X])
  let b := (X^2+X : (ZMod 81)[X])
  have h0 : (X+1 : (ZMod 81)[X])^3 = a+3*b := by dsimp [a,b]; ring
  obtain ⟨c,hc⟩ : ∃ c, (a+3*b)^3 = a^3+9*c :=
    ⟨a^2*b+3*a*b^2+3*b^3, by ring⟩
  obtain ⟨d,hd⟩ : ∃ d, (a^3+9*c)^3 = (a^3)^3+27*d :=
    ⟨(a^3)^2*c+9*a^3*c^2+27*c^3, by ring⟩
  have hz : (81 : (ZMod 81)[X]) = 0 := by exact CharP.cast_eq_zero _ 81
  change _ = a^27
  have he (z : (ZMod 81)[X]) : z^81 = (((z^3)^3)^3)^3 := by rw [← pow_mul, ← pow_mul, ← pow_mul]
  rw [he, h0, hc, hd]
  linear_combination (((a^3)^3)^2*d+27*((a^3)^3)*d^2+243*d^3)*hz

private theorem triple_scale (a j : ℕ) :
    row (81*a) (3*j) ≡ row (27*a) j [ZMOD 81] := by
  have h : (X+1 : (ZMod 81)[X])^(81*a) = expand (ZMod 81) 3 ((X+1)^(27*a)) := by
    rw [pow_mul, expand81, pow_mul]; simp only [map_pow]
  have hh := congrArg (fun f : (ZMod 81)[X] => f.coeff (3*j)) h
  simp only [coeff_expand_mul' (by decide : 0<3), coeff_X_add_one_pow] at hh
  exact Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff ..).mp hh)

private theorem bin_three_tower (a k : ℕ) :
    row (a*3^(k+3)) (3^(k+3)) ≡ row (a*27) 27 [ZMOD 81] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := triple_scale (a*3^k) (3^(k+3))
    convert h.trans (by convert ih using 2 <;> ring) using 2 <;> ring

private theorem three_values (k : ℕ) :
    row (2*3^(k+1)) (3^(k+1)) ≡ 20 [ZMOD 81] ∧
    row (3*3^(k+1)) (3^(k+1)) ≡ 3 [ZMOD 81] := by
  have finite_case (q : ℕ) (hq : q=3 ∨ q=9 ∨ q=27) :
      row (2*q) q ≡ 20 [ZMOD 81] ∧ row (3*q) q ≡ 3 [ZMOD 81] := by
    unfold row
    rw [Nat.choose_eq_factorial_div_factorial (by omega : q≤2*q), Nat.choose_eq_factorial_div_factorial (by omega : q≤3*q)]
    rcases hq with rfl | rfl | rfl <;> decide
  cases k with
  | zero => exact finite_case 3 (by simp)
  | succ k =>
    cases k with
    | zero => exact finite_case 9 (by simp)
    | succ k =>
      have h := finite_case 27 (by simp)
      exact ⟨(bin_three_tower 2 k).trans h.1,(bin_three_tower 3 k).trans h.2⟩

private theorem times_row {a q : ℕ} (ha : 0<a) (hq : 0<q) :
    (a : ℤ)*row ((a-1)*q+(q-1)) (q-1) = row (a*q) q := by
  have he := Nat.add_one_mul_choose_eq ((a-1)*q+(q-1)) (q-1)
  rw [Nat.add_assoc,Nat.sub_add_cancel hq, ← Nat.succ_mul, show (a-1).succ=a by omega,
    mul_right_comm] at he
  unfold row
  exact_mod_cast Nat.eq_of_mul_eq_mul_right hq he

theorem ternary_moments (k : ℕ) :
    moment (3^(k+1)-1) 1 ≡ 18 [ZMOD 27] ∧ moment (3^(k+1)-1) 2 ≡ 9 [ZMOD 27] := by
  let q := 3^(k+1)
  have hq : 0<q := by dsimp [q]; positivity
  have ⟨A,B⟩ := three_values k
  have h2 := times_row (a:=2) (by decide) hq
  have h3 := times_row (a:=3) (by decide) hq
  have hA := Int.modEq_iff_dvd.mp A
  have hB := Int.modEq_iff_dvd.mp B
  obtain ⟨u,hu⟩ := hA
  obtain ⟨v,hv⟩ := hB
  constructor
  · apply (shift_first_closed (k:=k+1) (by decide : Odd 3)).trans
    apply Int.modEq_iff_dvd.mpr
    use -6*u+2
    unfold row at hu
    linear_combination -2*hu
  · apply (shift_second_closed (p:=3) (k+1)).trans
    apply Int.modEq_iff_dvd.mpr
    change (27:ℤ) ∣ 9-(row (2*q+(q-1)) (q-1)-2*row (q+(q-1)) (q-1)+1)
    change (20:ℤ)-row (2*q) q = 81*u at hu
    change (3:ℤ)-row (3*q) q = 81*v at hv
    norm_num at h2 h3
    use 1+v-3*u
    linarith

private theorem low_coeff (k r j : ℕ) (hj : j < r*3^k) (hq : j < 3^(k+1)) :
    (3:ℤ)^(r+1) ∣ coeff (3^(k+1)-1) r j := by
  induction r generalizing j with
  | zero => simp at hj
  | succ r ih =>
    rw [coeff]
    apply Finset.dvd_sum
    intro i hi
    have hi' := mem_range.mp hi
    have base (b : ℕ) (hb : 0<b) (hlt : b<3^(k+1)) : (3:ℤ) ∣ h (3^(k+1)-1) b := by
      have hv : padicValNat 3 b < k+1 := by
        by_contra! hh
        exact hlt.not_ge (Nat.le_of_dvd hb ((padicValNat_dvd_iff_le hb.ne').mpr hh))
      have h := shift_factor hb (by omega : padicValNat 3 b+1≤k+1)
      exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (by simpa using h)) _
    by_cases hl : i+1 < 3^k
    · have hv : padicValNat 3 (i+1) < k := by
        by_contra! hh
        exact hl.not_ge (Nat.le_of_dvd (by omega) ((padicValNat_dvd_iff_le (by omega)).mpr hh))
      have ha := shift_factor (by omega : 0 < i+1) (by omega : padicValNat 3 (i+1)+2≤k+1)
      have hb := coeff_bound (n:=3^(k+1)-1) base r (j-1-i) (Or.inl (by omega))
      rw [show r+1+1=2+r by omega, pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (by exact_mod_cast ha)) _) hb
    · rw [Nat.succ_mul] at hj
      rw [pow_succ']
      exact mul_dvd_mul (base _ (by omega) (by omega)) (ih _ (by omega) (by omega))

theorem ternary_cube (k : ℕ) : (3:ℤ)^4 ∣ moment (3^(k+1)-1) 3 := by
  apply Finset.dvd_sum
  intro j hj
  have hq : j < 3^(k+1) := by
    have := mem_range.mp hj
    have hpos : 0<3^(k+1) := by positivity
    omega
  exact dvd_mul_of_dvd_right (low_coeff k 3 j (by simpa [pow_succ'] using hq) hq) _

theorem ternary_exponent (k : ℕ) (t : ℤ) (ht : 3 ∣ t) :
    (3:ℤ)^(3+padicValInt 3 t) ∣ B (3^(k+1)-1) t - 1 := by
  let n := 3^(k+1)-1
  let M := (3:ℤ)^(3+padicValInt 3 t)
  have hn : 2 ≤ n := by
    have h := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 1≤k+1)
    dsimp [n]; simp only [pow_one] at h; omega
  obtain ⟨h1,h2⟩ := ternary_moments k
  have hm1 : (3:ℤ)^3 ∣ moment n 1 - moment 2 1 := by
    have he : moment 2 1 = 18 := by decide
    rw [he]
    exact Int.modEq_iff_dvd.mp h1.symm
  have hm2 : (3:ℤ)^3 ∣ moment n 2 - moment 2 2 := by
    have he : moment 2 2 = 36 := by decide
    rw [he]
    exact Int.modEq_iff_dvd.mp (h2.trans (by decide : (9:ℤ) ≡ 36 [ZMOD 27])).symm
  have ha := newton_term (p:=3) (r:=1) (e:=3) (t:=t) (by decide) (by simp) hm1
  have hb := newton_term (p:=3) (r:=2) (e:=3) (t:=t) (by decide) (by simp [padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣2)]) hm2
  have base : M ∣ (∑ r ∈ range (2+1), Ring.choose t r * moment n r)-1 := by
    have eqn : (∑ r ∈ range (2+1), Ring.choose t r * moment n r)-1 =
        Ring.choose t 1*(moment n 1-moment 2 1)+ Ring.choose t 2*(moment n 2-moment 2 2)
          + (B 2 t-1) := by simp [B,sum_range_succ,moment_zero]; ring
    rw [eqn]
    exact dvd_add (dvd_add ha hb) (ternary_base t ht)
  have extend (j : ℕ) (hj : 2 ≤ j) :
      M ∣ (∑ r ∈ range (j+1), Ring.choose t r * moment n r)-1 := by
    induction j,hj using Nat.le_induction with
    | base => exact base
    | succ j hj ih =>
      rw [sum_range_succ, add_sub_right_comm]
      apply dvd_add ih
      by_cases h3 : j+1=3
      · rw [h3]
        exact newton_term (r:=3) (by decide) (by simp [padicValNat_self]) (ternary_cube k)
      · have hv := padicValNat_add_le_self (p:=3) (a:=j+1) (by omega)
        exact newton_term (r:=j+1) (by omega) (by omega) (shift_moments _ _)
  exact extend n hn

end LegendrePowers