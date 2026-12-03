import AperyLiftGammaShift
import AperyResidues

namespace AperyLiftGamma
open Finset AperyBernoulli OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

/-- The finite shifted tail needed by the constant remainder of the
hypergeometric certificate. -/
theorem remainder_sum (hp : 7≤p) :
    pDvdRat p 1 ((∑ i ∈ range (p-2), (invAt i)^2*(invAt (i+1))^3)+10) := by
  let n := p-2
  let last := invAt n
  have hl := inv_integral (p:=p) n (by dsimp [n]; omega)
  have leq : 1+last=(p:ℚ)*last := by
    dsimp [last,invAt,n]
    rw [Nat.cast_sub (by omega : 2≤p),Nat.cast_ofNat]
    have h : (p:ℚ)-2+1≠0 := by
      have : (7:ℚ)≤p := by exact_mod_cast hp
      linarith
    field_simp [h]
    <;> ring
  have ld : pDvdRat p 1 (1+last) := by
    rw [leq]; simpa using pDvdRat_mul (prime_power (p:=p) 1) hl
  have frac (i : ℕ) : (invAt i)^2*(invAt (i+1))^3 =
      (invAt i)^2-3*invAt i+3*invAt (i+1)+2*(invAt (i+1))^2+(invAt (i+1))^3 := by
    simp only [invAt,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have sumshift (k : ℕ) : (∑ i ∈ range n, (invAt (i+1))^k)=powerSum k (p-1)-1 := by
    have e := sum_range_succ' (fun j => (invAt j)^k) n
    rw [show n+1=p-1 by dsimp [n]; omega] at e
    simpa [powerSum,invAt] using (eq_sub_of_add_eq e.symm)
  have powerlast (k : ℕ) : (∑ i ∈ range n, (invAt i)^k)=powerSum k (p-1)-last^k := by
    have e := power_succ k n
    rw [show n+1=p-1 by dsimp [n]; omega] at e
    exact eq_sub_of_add_eq e.symm
  have exactSum : (∑ i ∈ range n, (invAt i)^2*(invAt (i+1))^3)+10 =
      3*powerSum 2 (p-1)+powerSum 3 (p-1)+(1+last)*(4-last) := by
    simp_rw [frac]
    simp only [sum_add_distrib,sum_sub_distrib,←mul_sum]
    rw [sumshift 2,sumshift 3,powerlast 2]
    have a := powerlast 1
    have b := sumshift 1
    simp only [pow_one] at a b
    rw [a,b]
    ring
  rw [show p-2=n by rfl,exactSum]
  exact pDvdRat_add (pDvdRat_add (pDvdRat_mul (pDvdRat_of_int_zero p 3)
    (harmonic_vanish 2 (by decide) (by omega))) (harmonic_vanish 3 (by decide) (by omega)))
    (pDvdRat_mul ld (pDvdRat_sub (pDvdRat_of_int_zero p 4) hl))

/-- The harmonic coefficient of the first-order correction of the main sum.
This equality precedes any reduction modulo p. -/
theorem linear_sum (p : ℕ) (m a b d e : ℚ) :
    (∑ i ∈ range (p-1), (invAt i)^2*
      (1+(2*m+a+b)*powerSum 1 i-(m+d+e)*powerSum 1 (i+1))) =
    powerSum 2 (p-1)+(m+a+b-d-e)*(∑ i ∈ range (p-1), (invAt i)^2*powerSum 1 i) -
      (m+d+e)*powerSum 3 (p-1) := by
  change _ = (∑ i ∈ range (p-1), (invAt i)^2) + _ - _*(∑ i ∈ range (p-1), (invAt i)^3)
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [power_succ,pow_one]
  ring

#print axioms remainder_sum
#print axioms linear_sum
end AperyLiftGamma
