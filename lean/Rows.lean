import Mathlib
import Whipple

/-!
# OEIS A363984: supercongruences for a Legendre transform of A363983

Source: https://oeis.org/A363984
Credit: Sudharsan Rajendiran

A363984(n) = `Sum_{k = 0..n} (-1)^(n+k) binomial(n,k) binomial(n+k,k) A363983(k)` (offset 0), where
A363983(n) = `Sum_{k = floor((n+1)/2)..n} (-1)^(n+k) binomial(n,k) binomial(n+k-1,k) binomial(2k,n)`.
The entry (Peter Bala) conjectures that the sequence satisfies the pair of congruences
`u(n p^r - 1) ≡ u(n p^(r-1) - 1) (mod p^(3r))` and `u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))`,
both for all primes `p ≥ 5` and all positive integers `n` and `r`. We state both as a conjunction.

Conventions: all binomial coefficients here have nonnegative arguments except `binomial(-1, 0)`
for `n = k = 0` in A363983, which is `1`; we use `Nat.choose` with `n + k - 1` (truncated
subtraction gives `Nat.choose 0 0 = 1` in that case). Values are in `ℤ`.
-/

namespace OMA.S_oeis_a363984

/-- A363983(n) = Sum_{k = floor((n+1)/2)..n} (-1)^(n+k) C(n,k) C(n+k-1,k) C(2k,n). -/
def b (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc ((n + 1) / 2) n,
    (-1) ^ (n + k) * ((n.choose k * (n + k - 1).choose k * (2 * k).choose n : ℕ) : ℤ)

/-- A363984(n) = Sum_{k = 0..n} (-1)^(n+k) C(n,k) C(n+k,k) A363983(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ (n + k) * ((n.choose k * (n + k).choose k : ℕ) : ℤ) * b k

open Finset Whipple

def row (x : ℤ) (j : ℕ) : ℤ :=
  (-1)^j * ∑ k ∈ Icc j (2*j), Ring.choose x k * P x k *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)

lemma row_whipple (x : ℤ) (j : ℕ) (hj : 0 < j) :
    j * row x j = rhs x j := row_identity x j hj

lemma row_zero (x : ℤ) : row x 0 = 1 := by simp [row, P]

private def term (m k j : ℕ) : ℤ :=
  (-1)^j * ((m.choose k * (m+k).choose k : ℕ) : ℤ) *
    ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)

lemma a_rows_of_product (m H : ℕ) (hm : m ≤ H) (x : ℤ)
    (hx : ∀ k, Ring.choose x k * P x k = ((m.choose k * (m+k).choose k : ℕ) : ℤ)) :
    a m = (-1)^m * ∑ j ∈ range (H+1), row x j := by
  classical
  have vanish (k j : ℕ) (h : m < k ∨ k < j ∨ 2*j < k) : term m k j = 0 := by
    rcases h with h | h | h <;> simp [term, Nat.choose_eq_zero_of_lt h]
  calc
    a m = (-1)^m * ∑ k ∈ range (m+1), ∑ j ∈ Icc ((k+1)/2) k, term m k j := by
      unfold a b
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold term
      rw [pow_add, pow_add]
      rcases neg_one_pow_eq_or (R := ℤ) k with h | h <;> rw [h] <;> ring
    _ = (-1)^m * ∑ k ∈ range (m+1), ∑ j ∈ range (H+1), term m k j := by
      congr 1
      apply sum_congr rfl
      intro k hk
      apply sum_subset
      · intro j hj
        simp only [mem_Icc, mem_range] at *
        omega
      · intro j hj hn
        simp only [mem_Icc] at hn
        apply vanish
        omega
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp only [row, mul_sum, hx]
      have ext (k : ℕ) : (-1 : ℤ)^j * (((m.choose k * (m+k).choose k : ℕ) : ℤ) *
          ((k.choose j * (k+j-1).choose j * (2*j).choose k : ℕ) : ℤ)) = term m k j := by
        unfold term
        ring
      simp_rw [ext]
      let all := range (m+1) ∪ Icc j (2*j)
      trans ∑ k ∈ all, term m k j
      · apply sum_subset (subset_union_left)
        intro k _ hn
        apply vanish
        simp only [mem_range] at hn
        omega
      · symm
        apply sum_subset (subset_union_right)
        intro k _ hn
        apply vanish
        simp only [mem_Icc] at hn
        omega

lemma a_rows_pos (H : ℕ) : a H = (-1)^H * ∑ j ∈ range (H+1), row (H : ℤ) j := by
  apply a_rows_of_product H H le_rfl
  intro k
  unfold P
  rw [← Nat.cast_add, Ring.choose_natCast, Ring.choose_natCast, Nat.cast_mul]

lemma reflected_product (m k : ℕ) :
    Ring.choose (-((m:ℤ)+1)) k * P (-((m:ℤ)+1)) k =
      ((m.choose k * (m+k).choose k : ℕ) : ℤ) := by
  unfold P
  rw [Ring.choose_neg, show -((m:ℤ)+1) + k = -((m:ℤ)+1-k) by ring, Ring.choose_neg]
  simp only [show (m:ℤ)+1+k-1 = ↑(m+k) by push_cast; ring,
    show (m:ℤ)+1-k+k-1 = m by ring, Ring.choose_natCast, Nat.cast_mul]
  rcases Int.units_eq_one_or (Int.negOnePow k) with h | h <;> simp [h, mul_comm]

lemma a_rows_neg (H : ℕ) (hH : 0 < H) :
    a (H-1) = (-1)^(H-1) * ∑ j ∈ range (H+1), row (-(H:ℤ)) j := by
  apply a_rows_of_product (H-1) H (by omega)
  intro k
  rw [show -(H:ℤ) = -(((H-1:ℕ):ℤ)+1) by omega]
  exact reflected_product _ _

#print axioms a_rows_pos
#print axioms a_rows_neg
end OMA.S_oeis_a363984
