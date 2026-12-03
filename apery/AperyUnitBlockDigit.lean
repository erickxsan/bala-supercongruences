import AperyUnitExpansion

namespace AperyBernoulli
open Finset OeisA363986Part23 OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple AperySigned
variable {p : ℕ} [Fact p.Prime]

def weight (x : ℤ) (t : ℕ) : ℤ := (P (-x) t)^2 * P x t

theorem unit_term_expansion (hp : 7≤p) (x : ℤ) (t i : ℕ) (hi : i+1<p) :
    let v : ℚ := invAt i
    let W : ℚ := weight x t
    Expansion p (normalized (x*p) (p*t+(i+1))) (W*v^2)
      (W*((x-2*t)*v^3-x*powerSum 1 i*v^2)) := by
  intro v W
  let a := prefixRatio p (-x) t i*multiplier p (-x) t
  let b := prefixRatio p x t (i+1)*multiplier p x t
  let k := p*t+(i+1)
  have ha := unit_expansion hp (-x) t i (by omega)
  have hb := unit_expansion hp x t (i+1) hi
  have hi' := shifted_inverse t i hi
  have hW := Expansion.const (pDvdRat_of_int_zero p (weight x t))
  have eq : normalized (x*p) k=W*a*a*b*((k:ℚ)⁻¹)*((k:ℚ)⁻¹) := by
    dsimp only [normalized,k,a,b,W,weight]
    rw [show p*t+(i+1)-1=p*t+i by omega,← neg_mul,prefix_exact (-x) t i,prefix_exact x t (i+1),
      (P_scaled_exact (-x) t).1,(P_scaled_exact x t).1]
    push_cast
    have nz : (p:ℚ)*t+(i+1)≠0 := by positivity
    field_simp <;> ring
  rw [show normalized (x*p) (p*t+(i+1))=_ from eq]
  convert ((((hW.mul ha).mul ha).mul hb).mul hi').mul hi' using 1
  · dsimp [v,W]; ring
  · dsimp [v,W]; rw [power_succ,pow_one]; push_cast; ring

theorem unit_block_digit (hp : 7≤p) (x : ℤ) (t : ℕ) :
    pDvdRat p 4 ((∑ i ∈ range (p-1), (term (x*p) (p*t+(i+1)):ℚ))-
      correction p*x^2*(2-3*x)*weight x t) := by
  let m := p-1
  let W : ℚ := weight x t
  have err := pDvdRat_sum (s:=range m) (fun i hi =>
    (unit_term_expansion hp x t i (by have := mem_range.mp hi; dsimp [m] at *; omega)).error)
  have simple : pDvdRat p 2 ((∑ i ∈ range m, normalized (x*p) (p*t+(i+1)))-
      W*(powerSum 2 m+p*((x-2*t)*powerSum 3 m-x*doubleSum p))) := by
    convert err using 1
    rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,sum_sub_distrib,←mul_sum]
    have ee : doubleSum p=∑ j ∈ range m, powerSum 1 j*invAt j^2 := by
      rw [show p=m+1 by dsimp [m]; omega,doubleSum,sum_range_succ']
      simp only [Nat.cast_zero,inv_zero,zero_pow (by decide : 2≠0),zero_mul,add_zero]
      apply sum_congr rfl; intro j _; rw [sum_range_succ']; simp [powerSum,invAt,mul_comm]
    rw [ee]
    dsimp only [W,powerSum]
    simp_rw [mul_assoc (x:ℚ)]
    rw [←mul_sum]; ring
  have H := inverse_square_bernoulli hp
  have inv3 := pDvdRat_inv_nat (p:=p) (by decide : 0<3) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  have h2 := pDvdRat_mul inv3 H
  have p1 := prime_power (p:=p) 1
  have h3 := pDvdRat_mul (pDvdRat_mul p1 (pDvdRat_of_int_zero p (x-2*(t:ℤ))))
    (harmonic_vanish (p:=p) 3 (by decide) (by omega))
  have hz := pDvdRat_mul (pDvdRat_mul p1 (pDvdRat_of_int_zero p x)) (double_bernoulli hp)
  have z := pDvdRat_sub (pDvdRat_add h2 h3) hz
  have hW := pDvdRat_of_int_zero p (weight x t)
  have d := pDvdRat_add simple (pDvdRat_mul hW z)
  have px := pDvdRat_mul p1 (pDvdRat_of_int_zero p x)
  have final := pDvdRat_mul (pDvdRat_pow px 2) d
  convert final using 1
  dsimp only [W,m,correction]
  have each (i : ℕ) := normalize (x*(p:ℤ)) (p*t+(i+1)) (by omega)
  simp_rw [each]
  rw [←mul_sum]
  push_cast; ring

#print axioms unit_block_digit
end AperyBernoulli

