import LegendrePrime
namespace LegendrePowers
open Finset OeisA363986Part23

private def V (q i : ℕ) : ℤ := (-1)^i * (q-1).choose i
private def W (q i : ℕ) : ℤ := (q+i).choose i
private def x (q i : ℕ) : ℚ := (q : ℚ)/i

private theorem rec_V {q i : ℕ} (hi : i+1 < q) :
    (V q (i+1) : ℚ) = V q i * (1-x q (i+1)) := by
  have hh := Nat.choose_succ_right_eq (q-1) i
  have hq : q-1-i + (i+1) = q := by omega
  have eqn : ((q-1-i : ℕ) : ℚ) + ((i : ℚ)+1) = q := by exact_mod_cast hq
  have hb : ((q-1).choose (i+1) : ℚ) * ((i : ℚ)+1) =
      ((q-1).choose i : ℚ) * ((q-1-i : ℕ) : ℚ) := by exact_mod_cast hh
  simp only [V, x, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  linear_combination -hb - ((q-1).choose i : ℚ)*eqn

private theorem rec_W (q i : ℕ) :
    (W q (i+1) : ℚ) = W q i * (1+x q (i+1)) := by
  have hh := Nat.add_one_mul_choose_eq (q+i) i
  simp only [W, x, Int.cast_natCast, Nat.cast_add, Nat.cast_one, ← Nat.add_assoc]
  field_simp
  have hh' : ((q:ℚ)+i+1) * (↑((q+i).choose i) : ℚ) =
      ((q+i+1).choose (i+1) : ℚ) * ((i : ℚ)+1) := by exact_mod_cast hh
  linarith

private theorem choose_quot (q i : ℕ) :
    ((q+i).choose (i+1) : ℚ) = x q (i+1) * W q i := by
  have hh := Nat.choose_succ_right_eq (q+i) i
  rw [Nat.add_sub_cancel] at hh
  simp only [x, W, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  field_simp
  exact_mod_cast hh.trans (Nat.mul_comm _ _)

private theorem choose_from_V {q i : ℕ} (hi : i+1 < q) :
    (q.choose (i+1) : ℚ) = (-1 : ℚ)^i * x q (i+1) * V q i := by
  have hh := Nat.add_one_mul_choose_eq (q-1) i
  rw [Nat.sub_add_cancel (by omega)] at hh
  simp only [V, x, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Nat.cast_add, Nat.cast_one]
  field_simp
  have he : ((-1 : ℚ)^i)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have hz : (q : ℚ) * ((q-1).choose i : ℚ) = (q.choose (i+1) : ℚ) * ((i : ℚ)+1) := by
    exact_mod_cast hh
  linear_combination -hz - (q : ℚ)*((q-1).choose i : ℚ)*he

variable {p : ℕ} [hp : Fact p.Prime]

private theorem x_small {k j : ℕ} (hj : 0 < j) (hlt : j < p^k) :
    pDvdRat p 1 (x (p^k) j) := by
  have hv : padicValNat p j < k := by
    by_contra! hh
    exact hlt.not_ge (Nat.le_of_dvd hj ((padicValNat_dvd_iff_le hj.ne').mpr hh))
  apply pDvdRat_mono (by omega : 1 ≤ k-padicValNat p j)
  apply pDvdRat_div_nat hp.out hj le_rfl hv.le
  exact pDvdRat_of_int (p^k : ℕ) (by simp)

private theorem V_integral (q i : ℕ) : pDvdRat p 0 (V q i : ℚ) := pDvdRat_of_int_zero _ _
private theorem W_integral (q i : ℕ) : pDvdRat p 0 (W q i : ℚ) := pDvdRat_of_int_zero _ _

private theorem V_one {k i : ℕ} (hi : i < p^k) : pDvdRat p 1 ((V (p^k) i : ℚ)-1) := by
  induction i with
  | zero => simpa [V] using pDvdRat_zero p 1
  | succ i ih =>
    have hx := x_small (by omega : 0 < i+1) hi
    have hv := pDvdRat_sub (ih (by omega)) (pDvdRat_mul (V_integral (p^k) i) hx)
    rw [rec_V hi]
    convert hv using 1 <;> ring

private theorem VW_one {k i : ℕ} (hi : i < p^k) :
    pDvdRat p 2 ((V (p^k) i : ℚ) * W (p^k) i - 1) := by
  induction i with
  | zero => simpa [V,W] using pDvdRat_zero p 2
  | succ i ih =>
    have hx := x_small (by omega : 0 < i+1) hi
    have h0 := pDvdRat_mul (V_integral (p:=p) (p^k) i) (W_integral (p^k) i)
    have hv := pDvdRat_sub (ih (by omega)) (pDvdRat_mul h0 (pDvdRat_pow hx 2))
    rw [rec_V hi, rec_W]
    convert hv using 1 <;> ring

/-- The weight times the first coefficient is a discrete difference
minus twice the square of an ordinary binomial, modulo p cubed. -/
theorem shift_first_term {k i : ℕ} (hi : i+1 < p^k) :
    (((p^k-1).choose (i+1) : ℤ) * h (p^k-1) (i+1)) ≡
      V (p^k) i - V (p^k) (i+1) - 2*( (p^k).choose (i+1) : ℤ)^2 [ZMOD (p : ℤ)^3] := by
  set q := p^k
  have hx := x_small (by omega : 0 < i+1) hi
  have hv := V_one (lt_trans (Nat.lt_succ_self i) hi)
  have hprod := VW_one (lt_trans (Nat.lt_succ_self i) hi)
  let v : ℚ := V q i
  let w : ℚ := W q i
  let z := x q (i+1)
  have vi : pDvdRat p 0 v := V_integral _ _
  have wi : pDvdRat p 0 w := W_integral _ _
  have vint : pDvdRat p 0 ((1-z)^2) := by
    apply pDvdRat_pow (k:=2) (M:=0)
    exact pDvdRat_sub (by simpa using pDvdRat_of_int_zero p 1) (pDvdRat_mono (by decide : 0≤1) hx)
  have a := pDvdRat_mul (pDvdRat_mul (pDvdRat_mul hx vi) vint) hprod
  have b := pDvdRat_mul (pDvdRat_mul (pDvdRat_pow hx 2) vi) hv
  have c := pDvdRat_mul (pDvdRat_pow hx 3) vi
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply int_dvd_of_pDvdRat
  have sq (j : ℕ) : ((-1:ℚ)^j)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have vs : (((q-1).choose (i+1) : ℚ))^2 = ((V q (i+1) : ℚ))^2 := by
    simp [V, mul_pow, sq]
  have eq1 : q-1+(i+1) = q+i := by omega
  unfold h
  push_cast
  rw [eq1, choose_quot, choose_from_V hi]
  rw [show ((q-1).choose (i+1) : ℚ) * (((q-1).choose (i+1) : ℚ)*_) =
      (((q-1).choose (i+1) : ℚ))^2 * (x q (i+1)*W q i) by ring, vs, rec_V hi]
  simp only [mul_pow, sq, one_mul]
  convert pDvdRat_add (pDvdRat_add a (pDvdRat_add b b)) c using 1 <;> dsimp [v,w,z,q] at * <;> ring

theorem shift_first_closed {k : ℕ} (hodd : Odd p) :
    moment (p^k-1) 1 ≡ -2*(((2*p^k).choose (p^k) : ℤ)-2) [ZMOD (p : ℤ)^3] := by
  set q := p^k
  have hq : 0 < q := pow_pos hp.out.pos _
  have heven : Even (q-1) := by
    obtain ⟨a,ha⟩ := hodd.pow (n:=k)
    exact ⟨a,by omega⟩
  have sum_terms := Int.ModEq.sum (s:=range (q-1)) (fun i hi =>
    shift_first_term (p:=p) (k:=k) (i:=i) (by have := mem_range.mp hi; change i+1<q; omega))
  change (∑ i ∈ range (q-1), ((q-1).choose (i+1) : ℤ)*h (q-1) (i+1)) ≡
    ∑ i ∈ range (q-1), (V q i - V q (i+1) - 2*((q.choose (i+1) : ℤ)^2)) [ZMOD (p : ℤ)^3] at sum_terms
  rw [sum_sub_distrib, sum_range_sub', ← mul_sum] at sum_terms
  have hs := Nat.sum_range_choose_sq q
  have hz : (∑ i ∈ range (q+1), (q.choose i : ℤ)^2) = ((2*q).choose q : ℤ) := by exact_mod_cast hs
  rw [sum_range_succ, show q = (q-1)+1 from (Nat.sub_add_cancel hq).symm] at hz
  rw [sum_range_succ'] at hz
  simp only [Nat.sub_add_cancel hq, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_pow] at hz
  rw [moment, sum_range_succ']
  simpa [coeff_one, V, heven.neg_one_pow, show (∑ i ∈ range (q-1), (q.choose (i+1) : ℤ)^2) =
      ((2*q).choose q : ℤ)-2 by linarith] using sum_terms

private theorem W_one {k i : ℕ} (hi : i < p^k) : pDvdRat p 1 ((W (p^k) i : ℚ)-1) := by
  induction i with
  | zero => simpa [W] using pDvdRat_zero p 1
  | succ i ih =>
    have hx := x_small (by omega : 0 < i+1) hi
    have hv := pDvdRat_add (ih (by omega)) (pDvdRat_mul (W_integral (p^k) i) hx)
    rw [rec_W]
    convert hv using 1 <;> ring

theorem shift_h_binomial {k j : ℕ} (hj : 0 < j) (hi : j < p^k) :
    h (p^k-1) j ≡ -((p^k).choose j : ℤ) [ZMOD (p : ℤ)^2] := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  set q := p^k
  have hx := x_small hj hi
  have hw := W_one (lt_trans (Nat.lt_succ_self i) hi)
  have wi := W_integral (p:=p) q i
  have vi := V_integral (p:=p) q i
  have err := pDvdRat_sub (pDvdRat_mul hx wi) hw
  have tot := pDvdRat_mul (pDvdRat_mul (pDvdRat_of_int_zero p ((-1:ℤ)^i)) vi) (pDvdRat_mul hx err)
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  apply int_dvd_of_pDvdRat
  have eq1 : q-1+(i+1) = q+i := by omega
  unfold h
  push_cast
  rw [eq1, choose_quot, choose_from_V hi]
  have vv : ((q-1).choose (i+1) : ℚ) = -((-1:ℚ)^i)*(V q (i+1) : ℚ) := by
    simp only [V, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_succ]
    have h2 : ((-1:ℚ)^i)^2=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    linear_combination -((q-1).choose (i+1) : ℚ)*h2
  rw [vv, rec_V hi]
  push_cast at tot
  convert tot using 1 <;> dsimp [q] <;> ring

end LegendrePowers