import LegendreShift
namespace LegendrePowers
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

def row (n j : ℕ) : ℤ := n.choose j
private def delta (j : ℕ) : ℤ := if j=0 then 1 else 0

private theorem row_conv (a b n : ℕ) :
    (∑ j ∈ range (n+1), row a j * row b (n-j)) = row (a+b) n := by
  unfold row
  exact_mod_cast (show (∑ j ∈ range (n+1), a.choose j * b.choose (n-j)) = (a+b).choose n by
    rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk])

theorem pair_congr {a b c d : ℤ}
    (ha : a ≡ c [ZMOD (p : ℤ)^2]) (hb : b ≡ d [ZMOD (p : ℤ)^2])
    (h1 : (p : ℤ) ∣ c) (h2 : (p : ℤ) ∣ b) :
    a*b ≡ c*d [ZMOD (p : ℤ)^3] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp ha
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hb
  obtain ⟨w,hw⟩ := h1
  obtain ⟨z,hz⟩ := h2
  apply Int.modEq_iff_dvd.mpr
  use u*z+w*v
  linear_combination b*hu + c*hv + (p:ℤ)^2*(u*hz+v*hw)

private theorem row_approx {k j : ℕ} (hj : j < p^k) :
    coeff (p^k-1) 1 j ≡ delta j - row (p^k) j [ZMOD (p : ℤ)^2] := by
  by_cases hz : j=0
  · simp [hz, coeff_one, delta, row, Int.ModEq.refl]
  · simpa [coeff_one, delta, row, hz] using shift_h_binomial (Nat.pos_of_ne_zero hz) hj

private theorem low_dvd {k j : ℕ} (hj : j < p^k) :
    (p : ℤ) ∣ delta j - row (p^k) j := by
  by_cases hz : j=0
  · simp [hz, delta, row]
  · simpa [delta,row,hz] using Int.natCast_dvd_natCast.mpr (hp.out.dvd_choose_pow hz hj.ne)

private theorem coeff_two_approx {k j : ℕ} (hj : j < p^k) :
    coeff (p^k-1) 2 j ≡ row (2*p^k) j - 2*row (p^k) j + delta j [ZMOD (p : ℤ)^3] := by
  set q := p^k
  let f := coeff (q-1) 1
  let g := fun j => delta j - row q j
  have hc : coeff (q-1) 2 j = ∑ i ∈ range (j+1), f i * f (j-i) := by
    rw [coeff, sum_range_succ']
    simp [f, coeff_one, Nat.sub_sub, add_comm 1]
  have hh : (∑ i ∈ range (j+1), f i*f (j-i)) ≡ ∑ i ∈ range (j+1), g i*g (j-i) [ZMOD (p : ℤ)^3] := by
    apply Int.ModEq.sum
    intro i hi
    have hi' : i ≤ j := by simpa using hi
    have hl : j-i < p^k := by omega
    have hb := row_approx (p:=p) hl
    apply pair_congr (row_approx (by omega : i<p^k)) hb (low_dvd (by omega : i<p^k)) _
    apply Int.modEq_zero_iff_dvd.mp
    exact (hb.of_dvd (dvd_pow_self _ (by decide))).trans (Int.modEq_zero_iff_dvd.mpr (low_dvd hl))
  rw [hc]
  apply hh.trans
  suffices eqn : (∑ i ∈ range (j+1), g i*g (j-i)) = row (2*q) j - 2*row q j + delta j by rw [eqn]
  have d (i : ℕ) : delta i = row 0 i := by cases i <;> simp [delta,row]
  simp only [g, d, sub_mul, mul_sub, sum_sub_distrib, row_conv, zero_add, add_zero, two_mul]
  ring

private theorem weighted_row (n b : ℕ) :
    (∑ j ∈ range (n+1), row n j * row b j) = row (b+n) n := by
  rw [← row_conv]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ n := by simpa using hj
  simp [row, Nat.choose_symm hle, mul_comm]

theorem shift_second_closed (k : ℕ) :
    moment (p^k-1) 2 ≡ row (2*p^k+(p^k-1)) (p^k-1) -
      2*row (p^k+(p^k-1)) (p^k-1) + 1 [ZMOD (p : ℤ)^3] := by
  set q := p^k
  have hq : 0 < q := pow_pos hp.out.pos _
  have hh := Int.ModEq.sum (s:=range ((q-1)+1)) (fun j hj =>
    (coeff_two_approx (p:=p) (k:=k) (j:=j) (by have := mem_range.mp hj; change j<q; omega)).mul_left (row (q-1) j))
  apply hh.trans
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
    show ∀ a b : ℤ, a*(2*b) = 2*(a*b) by intro a b; ring,
    ← mul_sum, weighted_row, delta, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, Nat.zero_lt_succ,
    if_true]
  simp [row, q, Int.ModEq.refl]

private theorem scale_tower (hp5 : 5 ≤ p) (a k : ℕ) :
    row (a*p^k) (p^k) ≡ (a : ℤ) [ZMOD (p : ℤ)^3] := by
  induction k with
  | zero => simp [row, Int.ModEq.refl]
  | succ k ih =>
    rw [pow_succ' p k, mul_left_comm]
    exact (choose_scale hp5 (a*p^k) (p^k)).trans ih

private theorem shifted_scale (hp5 : 5 ≤ p) (a k : ℕ) (ha : 0 < a) (ha' : a < p) :
    row ((a-1)*p^k+(p^k-1)) (p^k-1) ≡ 1 [ZMOD (p : ℤ)^3] := by
  set q := p^k
  have hq : 0 < q := pow_pos hp.out.pos _
  have eq1 : ((a-1)*q+(q-1))+1 = a*q := by
    rw [Nat.add_assoc,Nat.sub_add_cancel hq, ← Nat.succ_mul, show (a-1).succ = a by omega]
  have he := Nat.add_one_mul_choose_eq ((a-1)*q+(q-1)) (q-1)
  rw [eq1,Nat.sub_add_cancel hq, mul_right_comm] at he
  have he' := Nat.eq_of_mul_eq_mul_right hq he
  have hh := scale_tower hp5 a k
  change (↑((a*q).choose q) : ℤ) ≡ a [ZMOD (p : ℤ)^3] at hh
  rw [← he', Nat.cast_mul] at hh
  have hc : IsCoprime (p:ℤ) (a:ℤ) := Nat.isCoprime_iff_coprime.mpr
    (hp.out.coprime_iff_not_dvd.mpr (fun hd => ha'.not_ge (Nat.le_of_dvd ha hd)))
  apply Int.modEq_iff_dvd.mpr
  apply hc.pow_left.dvd_of_dvd_mul_left
  simpa only [row, mul_sub, mul_one] using Int.modEq_iff_dvd.mp hh

theorem shift_second_zero (hp5 : 5 ≤ p) (k : ℕ) :
    moment (p^(k+1)-1) 2 ≡ 0 [ZMOD (p:ℤ)^3] := by
  have h2 := shift_second_closed (p:=p) (k+1)
  have hA := shifted_scale hp5 3 (k+1) (by decide) (by omega)
  have hB := shifted_scale hp5 2 (k+1) (by decide) (by omega)
  apply h2.trans
  simpa using (hA.sub (hB.mul_left 2)).add (Int.ModEq.refl (n:=(p:ℤ)^3) 1)

theorem shift_exponent (hp5 : 5 ≤ p) (k : ℕ) (t : ℤ) :
    (p : ℤ)^(3+padicValInt p t) ∣ B (p^(k+1)-1) t - 1 := by
  have hq : p ≤ p^(k+1) := by simpa using Nat.pow_le_pow_right hp.out.pos (by omega : 1≤k+1)
  have h1 := shift_first_closed (k:=k+1) (hp.out.odd_of_ne_two (by omega))
  have hC := scale_tower hp5 2 (k+1)
  have r1 : moment (p^(k+1)-1) 1 ≡ 0 [ZMOD (p:ℤ)^3] := by
    apply h1.trans
    simpa [row] using (hC.sub (Int.ModEq.refl (n:=(p:ℤ)^3) 2)).mul_left (-2)
  have r2 := shift_second_zero hp5 k
  simpa using of_moments (n:=p^(k+1)-1) hp5 (by omega) 0 t (moment_zero _)
    (by simpa using Int.modEq_zero_iff_dvd.mp r1) (Int.modEq_zero_iff_dvd.mp r2)
    (fun r _ _ => shift_moments _ r)
end LegendrePowers