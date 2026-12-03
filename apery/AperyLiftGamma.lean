import AperyFactorialDigit
import Mathlib.Algebra.Polynomial.Coeff

namespace AperyLiftGamma
open Finset AperyBernoulli OeisA363986Part23
open Polynomial

/-- The normalized factorial polynomial with the unit arguments 1 through n. -/
noncomputable def gammaPoly (n : ℕ) : ℚ[X] :=
  ∏ i ∈ range n, (1+C (invAt i)*X)

noncomputable def elem (n k : ℕ) := (gammaPoly n).coeff k

@[simp] theorem elem_zero (n : ℕ) : elem n 0 = 1 := by
  induction n with
  | zero => simp [elem,gammaPoly]
  | succ n ih => simpa [elem,gammaPoly,prod_range_succ,mul_add,← mul_assoc] using ih

theorem elem_step (n k : ℕ) :
    elem (n+1) (k+1) = elem n (k+1) + invAt n * elem n k := by
  simp only [elem,gammaPoly,prod_range_succ,mul_add,mul_one,← mul_assoc,coeff_add,coeff_mul_X,
    coeff_mul_C]
  ring

private def newton (n k : ℕ) : Prop :=
  ((k+1:ℕ):ℚ)*elem n (k+1) =
  ∑ j ∈ range (k+1), (-1:ℚ)^j*elem n (k-j)*powerSum (j+1) n

private theorem newton_five (n : ℕ) : ∀ k<5, newton n k := by
  induction n with
  | zero =>
    intro k hk
    interval_cases k <;> norm_num [newton,elem,gammaPoly,powerSum,coeff_one]
  | succ n ih =>
    have h0 := ih 0 (by decide)
    have h1 := ih 1 (by decide)
    have h2 := ih 2 (by decide)
    have h3 := ih 3 (by decide)
    have h4 := ih 4 (by decide)
    intro k hk
    interval_cases k <;>
      norm_num [newton,sum_range_succ,elem_step,power_succ] at * <;>
      first | linear_combination h0 | linear_combination h1 + invAt n*h0
            | linear_combination h2 + invAt n*h1 | linear_combination h3 + invAt n*h2
            | linear_combination h4 + invAt n*h3

variable {p : ℕ} [Fact p.Prime]

private theorem small_inv (hp : 7≤p) {k : ℕ} (hk : k<5) :
    pDvdRat p 0 (((k+1:ℕ):ℚ)⁻¹) :=
  pDvdRat_inv_nat (Nat.succ_pos k) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)))

theorem elem_integral (n k : ℕ) (hn : n<p) : pDvdRat p 0 (elem n k) := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [elem,gammaPoly,coeff_one,pDvdRat_zero]
    exact pDvdRat_of_int_zero p 1
  | succ n ih =>
    cases k with
    | zero => rw [elem_zero]; exact pDvdRat_of_int_zero p 1
    | succ k =>
      rw [elem_step]
      exact pDvdRat_add (ih _ (by omega)) (pDvdRat_mul (inv_integral _ hn) (ih _ (by omega)))

omit [Fact p.Prime] in
private theorem signed_integral (j : ℕ) : pDvdRat p 0 ((-1:ℚ)^j) := by
  exact_mod_cast pDvdRat_of_int_zero p ((-1:ℤ)^j)

theorem elem_vanish (hp : 7≤p) {k : ℕ} (hk : k<5) :
    pDvdRat p 1 (elem (p-1) (k+1)) := by
  have h := pDvdRat_sum (s:=range (k+1)) (fun j hj =>
    pDvdRat_mul (pDvdRat_mul (signed_integral (p:=p) j) (elem_integral (p-1) (k-j) (by omega : p-1<p)))
    (harmonic_vanish (p:=p) (j+1) (by omega) (by have := mem_range.mp hj; omega)))
  rw [← newton_five (p-1) k hk] at h
  convert pDvdRat_mul (small_inv hp hk) h using 1
  field_simp

/-- At precision p² only the final power sum of Newton's identity survives. -/
theorem elem_digit (hp : 7≤p) {k : ℕ} (hk : k<5) :
    pDvdRat p 2 (((k+1:ℕ):ℚ)*elem (p-1) (k+1) - (-1:ℚ)^k*powerSum (k+1) (p-1)) := by
  rw [newton_five (p-1) k hk,sum_range_succ,Nat.sub_self,elem_zero,mul_one,add_sub_cancel_right]
  apply pDvdRat_sum
  intro j hj
  have h := mem_range.mp hj
  have e := elem_vanish hp (k:=k-j-1) (by omega)
  rw [show k-j-1+1=k-j by omega] at e
  exact pDvdRat_mul (pDvdRat_mul (signed_integral j) e)
    (harmonic_vanish (j+1) (by omega) (by omega))

#print axioms elem_digit
end AperyLiftGamma
