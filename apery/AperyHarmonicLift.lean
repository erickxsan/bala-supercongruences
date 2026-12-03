import AperyHarmonicSums
import AperyHarmonicDigit

namespace AperyBernoulli
open Finset OeisA363986Part23 AperyExpTransport
variable {p : ℕ} [Fact p.Prime]

theorem reflect_one (hp : 7≤p) :
    pDvdRat p 3 (2*powerSum 1 (p-1)+(p:ℚ)*powerSum 2 (p-1)) := by
  let m := p-1
  let x := invAt
  have each (j : ℕ) (hj : j∈range m) :
      pDvdRat p 3 (x (m-1-j)+x j+p*(x j)^2+(p:ℚ)^2*(x j)^3) := by
    have jj := mem_range.mp hj
    have h : j+1<p := by dsimp [m] at jj; omega
    have h' : m-1-j+1<p := by dsimp [m]; omega
    have r := pDvdRat_mul (prime_power (p:=p) 3) (pDvdRat_mul (pDvdRat_pow (inv_integral j h) 3)
      (inv_integral (m-1-j) h'))
    convert r using 1
    dsimp [x,invAt]
    have ee : ((m-1-j:ℕ):ℚ)+1=(p:ℚ)-(j+1) := by
      have eq : (m-1-j+1)+(j+1)=p := by dsimp [m] at *; omega
      have castEq : ((m-1-j:ℕ):ℚ)+1+(j+1:ℚ)=p := by exact_mod_cast eq
      linarith
    rw [ee]
    have a : (j+1:ℚ)≠0 := by positivity
    have b : (p:ℚ)-(j+1)≠0 := by exact_mod_cast (show (p:ℤ)-((j:ℤ)+1)≠0 by omega)
    field_simp; ring
  have all := pDvdRat_sum each
  simp only [sum_add_distrib,←mul_sum,sum_range_reflect] at all
  have h3 := pDvdRat_mul (prime_power (p:=p) 2) (harmonic_vanish (p:=p) 3 (by decide) (by omega))
  have D := pDvdRat_sub all h3
  convert D using 1
  simp only [x,m,powerSum,pow_one]; ring

private theorem alt_step (j : ℕ) (hj : j+1<p) :
    alt (p-1) (j+1) = (1-(p:ℚ)*invAt j)*alt (p-1) j := by
  have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq (p-1) j)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : j≤p-1),Nat.cast_sub (by omega : 1≤p)] at e
  push_cast at e
  dsimp only [alt,invAt]
  rw [pow_succ]
  field_simp
  first | linear_combination (-1:ℚ)^j*e | linear_combination -(-1:ℚ)^j*e | linear_combination e | linear_combination -e

private def prefixApprox (p k : ℕ) : ℚ := 1-(p:ℚ)*powerSum 1 k+(p:ℚ)^2*pairSum k

theorem alt_approx (k : ℕ) (hk : k<p) : pDvdRat p 3 (alt (p-1) k-prefixApprox p k) := by
  induction k with
  | zero => simp [alt,prefixApprox,powerSum,pairSum,pDvdRat_zero]
  | succ j ih =>
    have ii := inv_integral j hk
    have pi := pDvdRat_of_int_zero p (p:ℤ)
    have one : pDvdRat p 0 (1:ℚ) := pDvdRat_of_int_zero p 1
    have factor := pDvdRat_sub one (pDvdRat_mul pi ii)
    have D := pDvdRat_mul factor (ih (by omega))
    have err := pDvdRat_mul (prime_power (p:=p) 3) (pDvdRat_mul ii (pair_integral j (by omega : j<p)))
    convert pDvdRat_sub D err using 1
    rw [alt_step j hk]
    simp only [prefixApprox,power_succ,pair_succ,pow_one]; push_cast; ring

private theorem double_reindex (m : ℕ) :
    doubleSum (m+1)=∑ j ∈ range m, powerSum 1 j*(invAt j)^2 := by
  rw [doubleSum,sum_range_succ']
  simp only [Nat.cast_zero,inv_zero,zero_pow (by decide : 2≠0),zero_mul,add_zero]
  apply sum_congr rfl
  intro j _
  rw [sum_range_succ']
  simp [powerSum,invAt,mul_comm]

theorem harmonic_binomial_lift (hp : 7≤p) :
    let m := p-1
    pDvdRat p 3 (-2*powerSum 1 m + (p:ℚ)*(pairSum m+powerSum 2 m)
      -(p:ℚ)^2*(tripleSum m+doubleSum p)) := by
  intro m
  have each (j : ℕ) (hj : j∈range m) :=
    pDvdRat_mul (alt_approx (p:=p) (j+1) (by have := mem_range.mp hj; dsimp [m] at *; omega))
      (inv_integral j (by have := mem_range.mp hj; dsimp [m] at *; omega : j+1<p))
  have D := pDvdRat_sum each
  simp_rw [sub_mul] at D
  rw [sum_sub_distrib,harmonic_binomial] at D
  convert D using 1
  have he (j : ℕ) : prefixApprox p (j+1)*invAt j=invAt j-(p:ℚ)*(powerSum 1 j*invAt j+invAt j^2)+
      (p:ℚ)^2*(pairSum j*invAt j+powerSum 1 j*(invAt j)^2) := by
    simp only [prefixApprox,power_succ,pair_succ,pow_one]; ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,sum_add_distrib,sum_add_distrib,
    show p=m+1 by dsimp [m]; omega] -- both sides now use the same finite interval
  rw [double_reindex]
  simp only [tripleSum,pairSum,powerSum,pow_one]; ring

#print axioms reflect_one
#print axioms harmonic_binomial_lift
end AperyBernoulli

