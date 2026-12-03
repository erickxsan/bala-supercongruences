import AperyGaussBlocks
namespace AperyGauss
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23
open AperyDiagonal
variable {p : ℕ} [Fact p.Prime]

private theorem multiple_row (s : Bool) (N j r : ℕ) (hN : 0<N) (hr : p^r∣p*N) :
    pDvdRat p r ((row s (p*N) (p*j):ℚ)-row s N j) := by
  have pp := (Fact.out : p.Prime).pos
  by_cases hj : j=0
  · simp [hj,row,pDvdRat_zero]
  have hu : (p:ℤ)^r∣(N:ℤ)*p := by rw [mul_comm]; exact_mod_cast hr
  have neg : (p:ℤ)^r∣-(N:ℤ)*p := by rw [neg_mul]; exact dvd_neg.mpr hu
  have plus := positive_factor (N:ℤ) r hu j
  have minus := positive_factor (-(N:ℤ)) r neg j
  have hpq : (p:ℚ)≠0 := by positivity
  have hrate : ((p*N:ℕ):ℚ)/(p*j:ℕ)=(N:ℚ)/j := by push_cast; field_simp
  have hrel : Rel p r (row s (p*N) (p*j):ℚ) (row s N j:ℚ) := by
    rw [row_rat s (p*N) (p*j) (Nat.mul_pos pp hN) (Nat.mul_pos pp (by omega)),row_rat s N j hN (by omega),hrate]
    rw [show ((p*N:ℕ):ℤ)=(N:ℤ)*p by push_cast; ring,← neg_mul]
    apply Rel.mul
    · exact ((minus.2 (by omega)).smul _).mul minus.1
    · cases s
      · exact plus.1
      · exact (plus.2 (by omega)).smul _
  simpa using hrel.diff (pDvdRat_of_int_zero p (row s N j:ℤ))

private theorem unit_row (s : Bool) (N j r : ℕ) (hN : 0<N) (hj : ¬p∣j) (hr : p^r ∣ N) :
    pDvdRat p r (row s N j : ℚ) := by
  have jpos : 0<j := Nat.pos_of_ne_zero (fun h => hj (by simp [h]))
  have mass := Nat.add_one_mul_choose_eq (N-1) (j-1)
  rw [Nat.sub_add_cancel hN,Nat.sub_add_cancel jpos] at mass
  have hdiv : p^r ∣ j*N.choose j := by rw [mul_comm,← mass]; exact dvd_mul_of_dvd_left hr _
  have c := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hj
  have hc := (c.pow_left r).dvd_of_dvd_mul_left hdiv
  have ht : p^r∣row s N j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _
  exact pDvdRat_of_int (row s N j:ℤ) (by exact_mod_cast ht)

theorem gauss_input (s : Bool) (n : ℕ) :
    pDvdRat p 1 (((input s (p*n):ℚ)-input s n)/n) := by
  by_cases hn : n=0
  · simp [hn,pDvdRat_zero]
  let r := padicValNat p n+1
  have hr : p^r ∣ p*n := by rw [show p^r=p*p^(padicValNat p n) from pow_succ' _ _]; exact Nat.mul_dvd_mul_left _ pow_padicValNat_dvd
  let f (k : ℕ) := (row s (p*n) k:ℚ)
  let g (k : ℕ) := (row s n k:ℚ)
  let H (j : ℕ) := ∑ i ∈ range (p-1), f (p*j+(i+1))
  have unit (t : ℕ) : pDvdRat p r (H t) := by
    apply pDvdRat_sum
    intro i hi
    have hi' := mem_range.mp hi
    apply unit_row _ _ _ _ (Nat.mul_pos (Fact.out : p.Prime).pos (by omega)) _ hr
    exact fun e => (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : i+1<p))
      ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr e)
  have many (t : ℕ) : pDvdRat p r (f (p*t)-g t) := multiple_row s n t r (by omega) hr
  have split : ∑ k ∈ range (p*n), f k = ∑ t ∈ range n, f (p*t) + ∑ t ∈ range n, H t := by
    rw [AperyLucas.rectangles,← sum_add_distrib]
    apply sum_congr rfl; intro t _
    conv => lhs; arg 1; rw [← Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [sum_range_succ']; simp [H,add_comm]
  have d := pDvdRat_add (pDvdRat_add (pDvdRat_sum (s:=range n) (fun i _ => many i)) (many n))
    (pDvdRat_sum (s:=range n) (fun i _ => unit i))
  have hh : pDvdRat p r ((input s (p*n):ℚ)-input s n) := by
    convert d using 1
    change ((∑ k ∈ range (p*n+1),row s (p*n) k:ℕ):ℚ)-((∑ k ∈ range (n+1),row s n k:ℕ):ℚ)=_
    rw [Nat.cast_sum,Nat.cast_sum]
    change (∑ k ∈ range (p*n+1),f k)-(∑ k ∈ range (n+1),g k)=_
    rw [sum_range_succ,sum_range_succ,split,sum_sub_distrib]; ring
  simpa [r] using pDvdRat_div_nat (Fact.out : p.Prime) (Nat.pos_of_ne_zero hn)
    (le_refl (padicValNat p n)) (by dsimp [r]; omega : padicValNat p n≤r) hh

#print axioms gauss_input
end AperyGauss
