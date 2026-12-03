import AperyHarmonicBernoulli

namespace AperyBernoulli
open Finset OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

private theorem small_inv (n : ℕ) (h : 0<n) (hp : n<p) : pDvdRat p 0 (n:ℚ)⁻¹ :=
  pDvdRat_inv_nat h ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h hp))

theorem harmonic_first (hp : 7≤p) :
    pDvdRat p 3 (powerSum 1 (p-1)+(p:ℚ)^2*bernoulli (p-3)/3) := by
  have r := pDvdRat_mul (pDvdRat_of_int_zero p 3) (reflect_one hp)
  have h := pDvdRat_mul (prime_power (p:=p) 1) (inverse_square_bernoulli hp)
  have inv := small_inv 6 (by decide) (by omega : 6<p)
  convert pDvdRat_mul inv (pDvdRat_sub r h) using 1 <;> push_cast <;> ring

theorem harmonic_pair (hp : 7≤p) :
    pDvdRat p 2 (pairSum (p-1)+(p:ℚ)*bernoulli (p-3)/3) := by
  have H1 := harmonic_vanish (p:=p) 1 (by decide) (by omega)
  have Sq := pDvdRat_mul (pDvdRat_of_int_zero p 3) (pDvdRat_pow H1 2)
  have h := pDvdRat_sub Sq (inverse_square_bernoulli hp)
  have inv := small_inv 6 (by decide) (by omega : 6<p)
  convert pDvdRat_mul inv h using 1
  push_cast
  linear_combination (norm := ring) (1/2:ℚ)*newton_two (p-1)

def blockProduct (p : ℕ) (x : ℤ) (n : ℕ) : ℚ :=
  ∏ j ∈ range n, (1+(p:ℚ)*x*invAt j)

private def jet (t : ℚ) (n : ℕ) : ℚ :=
  1+t*powerSum 1 n+t^2*pairSum n+t^3*tripleSum n

private theorem prefix_jet (x : ℤ) (n : ℕ) (hn : n<p) :
    pDvdRat p 4 (blockProduct p x n - jet ((p:ℚ)*x) n) := by
  let t : ℚ := (p:ℚ)*x
  have h1 : pDvdRat p 1 t := by simpa [t] using pDvdRat_mul (prime_power (p:=p) 1) (pDvdRat_of_int_zero p x)
  induction n with
  | zero => simp [blockProduct,jet,powerSum,pairSum,tripleSum,pDvdRat_zero]
  | succ j ih =>
    have ii := inv_integral j hn
    have ht : pDvdRat p 0 t := pDvdRat_mono (by decide : 0≤1) h1
    have prod := pDvdRat_mul (ih (by omega)) (pDvdRat_add (pDvdRat_of_int_zero p 1) (pDvdRat_mul ht ii))
    have rep : pDvdRat p 0 (tripleSum j) := by
      apply pDvdRat_sum; intro i hi
      have e := mem_range.mp hi
      exact pDvdRat_mul (pair_integral i (by omega)) (inv_integral i (by omega))
    have tail := pDvdRat_mul (pDvdRat_pow h1 4) (pDvdRat_mul ii rep)
    convert pDvdRat_add prod tail using 1
    rw [show blockProduct p x (j+1)=blockProduct p x j*(1+t*invAt j) from prod_range_succ ..,
      jet,jet,show tripleSum (j+1)=tripleSum j+pairSum j*invAt j from sum_range_succ ..,
      power_succ,pair_succ,pow_one]
    dsimp only [t]; push_cast; ring

theorem factorial_block_digit (hp : 7≤p) (x : ℤ) :
    pDvdRat p 4 (blockProduct p x (p-1) -
      (1-(p:ℚ)^3*bernoulli (p-3)/3*x*(x+1))) := by
  let t : ℚ := (p:ℚ)*x
  have ht : pDvdRat p 1 t := by simpa [t] using pDvdRat_mul (prime_power (p:=p) 1) (pDvdRat_of_int_zero p x)
  have h1 := pDvdRat_mul ht (harmonic_first hp)
  have h2 := pDvdRat_mul (pDvdRat_pow ht 2) (harmonic_pair hp)
  have h3 := pDvdRat_mul (pDvdRat_pow ht 3) (triple_zero hp)
  have pfx := prefix_jet x (p-1) (by omega : p-1<p)
  convert pDvdRat_add (pDvdRat_add (pDvdRat_add pfx h1) h2) h3 using 1
  dsimp only [jet,t]; ring

#print axioms factorial_block_digit
end AperyBernoulli

