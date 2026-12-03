import AperyInputTelescope
import AperyUnitBlockDigit

namespace AperySigned
open Finset OMA.S_oeis_a363984 OMA.S_oeis_a363984.Whipple OeisA363986Part23 AperyBernoulli
variable {p : ℕ} [Fact p.Prime]

private theorem E_scaled_exact (x : ℤ) (k : ℕ) :
    ((E (x*p) (p*k):ℤ):ℚ)=multiplier p (-x) k*((E x k:ℤ):ℚ) := by
  by_cases hk : k=0
  · simp [hk,E,multiplier]
  have hp := (Fact.out : p.Prime).pos
  have hi := E_mass_identity (x*p) (Nat.mul_pos hp (Nat.pos_of_ne_zero hk))
  have hj := E_mass_identity x (Nat.pos_of_ne_zero hk)
  rw [← neg_mul] at hi
  have i := congrArg (Int.cast : ℤ → ℚ) hi
  have j := congrArg (Int.cast : ℤ → ℚ) hj
  simp only [Int.cast_mul,Int.cast_neg,Int.cast_natCast,Nat.cast_mul] at i j
  rw [(P_scaled_exact (-x) k).2 (by omega)] at i
  apply mul_left_cancel₀ (show (p:ℚ)*k≠0 by positivity)
  linear_combination i-(p:ℚ)*multiplier p (-x) k*j

theorem multiple_digit (hp : 7≤p) (x : ℤ) (t : ℕ) :
    pDvdRat p 4 (((term (x*p) (p*t):ℤ):ℚ)-term x t-
      correction p*(-x*t*(3*x-t)*term x t)) := by
  have h := pDvdRat_mul (row_multiplier_digit hp x t) (pDvdRat_of_int_zero p (term x t))
  convert h using 1
  simp only [term,Int.cast_mul,Int.cast_pow,E_scaled_exact,(P_scaled_exact x t).1]
  ring

theorem full_digit (hp : 7≤p) (x : ℤ) (n : ℕ) (hx : x≠0)
    (hw : weight x n=0) (he : boundaryTerm x (n+1)=0) :
    pDvdRat p 4 ((total (x*p) (p*n):ℚ)-total x n-
      correction p*x^3*((total (x-1) n:ℚ)-2*total x n)) := by
  let f (k : ℕ) := (term (x*p) k:ℚ)
  let g (k : ℕ) := (term x k:ℚ)
  let m (k : ℕ) := -x*(k:ℤ)*(3*x-k)*term x k
  let v (k : ℕ) := (2-3*x)*x^2*weight x k
  let rows (t : ℕ) := ∑ i ∈ range (p-1), f (p*t+(i+1))
  have cut : ∑ k ∈ range (p*n), f k=∑ t ∈ range n, f (p*t)+∑ t ∈ range n,rows t := by
    rw [AperyLucas.rectangles,←sum_add_distrib]
    apply sum_congr rfl; intro t _
    conv => lhs; arg 1; rw [←Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    rw [sum_range_succ']; simp [rows,add_comm]
  have mult (k : ℕ) : pDvdRat p 4 (f (p*k)-g k-correction p*(m k:ℚ)) := by
    simpa only [m,Int.cast_mul,Int.cast_neg,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] using multiple_digit hp x k
  have units (k : ℕ) : pDvdRat p 4 (rows k-correction p*(v k:ℚ)) := by
    convert unit_block_digit hp x k using 1; dsimp only [v,rows,f]; push_cast; ring
  have sumZ : ∑ k ∈ range (n+1), (m k+v k)=x^3*(total (x-1) n-2*total x n) := by
    apply mul_left_cancel₀ hx
    have hh := sum_congr (s₁:=range (n+1)) rfl (fun k _ => telescope x k)
    rw [sum_range_sub,he,show boundaryTerm x 0=0 by simp [boundaryTerm],sub_zero] at hh
    simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at hh
    dsimp only [m,v,weight,total]
    simp only [sum_add_distrib,←mul_sum]
    linear_combination hh
  have vn : v n=0 := by simp [v,hw]
  have sc : (∑ k ∈ range (n+1),(m k:ℚ)) + (∑ k ∈ range n,(v k:ℚ)) =
      (x:ℚ)^3*((total (x-1) n:ℚ)-2*total x n) := by
    have h := congrArg (Int.cast : ℤ → ℚ) sumZ
    simp only [sum_add_distrib,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_sub,Int.cast_ofNat] at h
    rw [sum_range_succ (f:=fun k => (v k:ℚ)),vn,Int.cast_zero,add_zero] at h; exact h
  have z := pDvdRat_add (pDvdRat_sum (s:=range (n+1)) (fun k _ => mult k))
    (pDvdRat_sum (s:=range n) (fun k _ => units k))
  convert z using 1
  rw [mul_assoc,←sc]
  change (↑(∑ k ∈ range (p*n+1), term (x*p) k):ℚ)-(↑(∑ k ∈ range (n+1),term x k):ℚ)-_=_
  simp only [Int.cast_sum,sum_sub_distrib,←mul_sum]
  change (∑ k ∈ range (p*n+1),f k)-(∑ k ∈ range (n+1),g k)-_=_
  rw [sum_range_succ (f:=f),cut,sum_range_succ (f:=fun k => f (p*k))]
  ring

#print axioms multiple_digit
#print axioms full_digit
end AperySigned

