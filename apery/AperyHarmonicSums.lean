import AperyBernoulli

namespace AperyBernoulli
open Finset OeisA363986Part23 AperyExpTransport

def invAt (i : ℕ) : ℚ := ((i:ℚ)+1)⁻¹
def powerSum (d n : ℕ) : ℚ := ∑ i ∈ range n, (invAt i)^d
def pairSum (n : ℕ) : ℚ := ∑ i ∈ range n, powerSum 1 i * invAt i
def tripleSum (n : ℕ) : ℚ := ∑ i ∈ range n, pairSum i * invAt i

theorem power_succ (d n : ℕ) : powerSum d (n+1)=powerSum d n+(invAt n)^d := sum_range_succ ..
theorem pair_succ (n : ℕ) : pairSum (n+1)=pairSum n+powerSum 1 n*invAt n := sum_range_succ ..

theorem newton_two (n : ℕ) : 2*pairSum n = (powerSum 1 n)^2-powerSum 2 n := by
  induction n with
  | zero => simp [pairSum,powerSum]
  | succ n ih => rw [pair_succ,power_succ,power_succ,pow_one]; linear_combination ih

theorem newton_three (n : ℕ) :
    6*tripleSum n = (powerSum 1 n)^3-3*powerSum 1 n*powerSum 2 n+2*powerSum 3 n := by
  induction n with
  | zero => simp [tripleSum,powerSum]
  | succ n ih =>
    rw [show tripleSum (n+1)=tripleSum n+pairSum n*invAt n from sum_range_succ ..,
      power_succ,power_succ,power_succ,pow_one]
    linear_combination ih+3*invAt n*newton_two n

def alt (n k : ℕ) : ℚ := (-1:ℚ)^k*n.choose k

private theorem signed_binomial (n : ℕ) : ∑ j ∈ range (n+1), alt n j = if n=0 then 1 else 0 := by
  have h := add_pow (-1:ℚ) 1 n
  simpa [alt,zero_pow_eq] using h.symm

theorem harmonic_binomial (n : ℕ) :
    ∑ j ∈ range n, alt n (j+1)*invAt j = -powerSum 1 n := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    let q (j : ℕ) := alt n (j+1)*invAt j
    have diff (j : ℕ) (hj : j∈range (n+1)) :
        alt (n+1) (j+1)*invAt j=q j+alt (n+1) (j+1)/(n+1:ℚ) := by
      have v := Nat.add_one_mul_choose_eq n j
      dsimp only [q,alt,invAt]
      rw [Nat.choose_succ_succ,Nat.cast_add]
      have n0 : (n+1:ℚ)≠0 := by positivity
      have j0 : (j+1:ℚ)≠0 := by positivity
      have hh : (n+1:ℚ)*n.choose j=(j+1:ℚ)*((n+1).choose (j+1):ℕ) := by
        simpa only [mul_comm (j+1:ℚ)] using (show (n+1:ℚ)*n.choose j=(((n+1).choose (j+1):ℕ):ℚ)*(j+1) by exact_mod_cast v)
      rw [Nat.choose_succ_succ,Nat.cast_add] at hh
      field_simp
      first | linear_combination hh | linear_combination -hh | linear_combination (-1:ℚ)^(j+1)*hh
    rw [sum_congr rfl diff,sum_add_distrib,sum_range_succ,show q n=0 by simp [q,alt],add_zero,ih,
      ←sum_div,power_succ,pow_one]
    have hh := signed_binomial (n+1)
    rw [sum_range_succ'] at hh
    simp only [alt,pow_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.succ_ne_zero,if_false] at hh
    change (∑ j ∈ range (n+1),alt (n+1) (j+1))+1=0 at hh
    rw [show ∑ j ∈ range (n+1),alt (n+1) (j+1) = -1 by linarith]
    simp [invAt]; ring

variable {p : ℕ} [Fact p.Prime]

theorem inv_integral (j : ℕ) (hj : j+1<p) : pDvdRat p 0 (invAt j) := by
  simpa [invAt] using pDvdRat_inv_nat (p:=p) (Nat.succ_pos j)
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hj))

theorem power_integral (n d : ℕ) (hn : n<p) : pDvdRat p 0 (powerSum d n) := by
  apply pDvdRat_sum
  intro j hj
  simpa using pDvdRat_pow (inv_integral j (by have := mem_range.mp hj; omega : j+1<p)) d

theorem pair_integral (n : ℕ) (hn : n<p) : pDvdRat p 0 (pairSum n) := by
  apply pDvdRat_sum
  intro j hj
  have h := mem_range.mp hj
  exact pDvdRat_mul (power_integral j 1 (by omega)) (inv_integral j (by omega))

theorem prime_power (r : ℕ) : pDvdRat p r ((p:ℚ)^r) := by simpa using pDvdRat_of_int ((p:ℤ)^r) (dvd_refl _)

theorem harmonic_vanish (d : ℕ) (hd : 0<d) (hle : d<p-1) : pDvdRat p 1 (powerSum d (p-1)) := by
  have rr (j : ℕ) (hj : j∈range (p-1)) : represents p ((invAt j)^d) (((j+1:ZMod p)⁻¹)^d) := by
    have hu := rep_inv (p:=p) (j+1) (Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp hj; omega))
    induction d with
    | zero => simpa using (rep_nat (p:=p) 1)
    | succ d ih =>
      by_cases dd : d=0
      · simpa [dd,invAt] using hu
      rw [pow_succ,pow_succ]
      exact rep_mul (ih (by omega) (by omega)) (by simpa [invAt] using hu)
  have hs := rep_sum _ rr
  rw [AperyResidues.inv_power_sum d hd hle] at hs
  exact rep_to_zero hs

#print axioms harmonic_binomial
#print axioms harmonic_vanish
end AperyBernoulli

