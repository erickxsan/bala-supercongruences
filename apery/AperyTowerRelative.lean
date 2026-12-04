import AperyTowerDescent
import Mathlib.Algebra.Polynomial.Roots

namespace AperyTowerMatrix.Fractions
open Matrix Polynomial

/-- Common integer-polynomial numerator and denominator of the normalized
matrix of positive length k. -/
noncomputable def numerator (k : ℕ) : M ℤ[X] := block ((k:ℤ[X])*X) k
noncomputable def denominator (k : ℕ) : ℤ[X] := ((k:ℤ[X])*factors ((k:ℤ[X])*X) (k-1))^2

private theorem cleared_at_nat (k n : ℕ) (hk : 0<k) :
    ev n (denominator k) • normalized (n:ℚ) (k-1)=(ev n).mapMatrix (numerator k) := by
  have ex : ev n X=(n:ℚ) := by simp [ev]
  simp only [numerator,denominator,normalized,map_block,map_pow,map_mul,map_natCast,map_factors,ex]
  rw [Nat.sub_add_cancel hk,Nat.cast_sub hk,Nat.cast_one,sub_add_cancel,smul_smul]
  have h (j : ℕ) : 0 < factors ((k:ℚ)*n) j := by
    induction j with
    | zero => simp [factors]
    | succ j ih => rw [factors]; positivity
  rw [mul_inv_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by positivity) (h _).ne')),one_smul]

/-- Transfer the uniform polynomial representation at natural samples
to an identity in the integer polynomial ring. All denominators remain
visible, including the nonunit normalization. -/
theorem polynomial_identity {p : ℕ} [Fact p.Prime] (a : ℕ) (q : ℤ[X]) (P : M ℤ[X])
    (reg : Regular p q)
    (eqn : ∀ n, transfer p (a+1) n-transfer p a n=
      (p:ℚ)^(3*(a+1)) • ((ev n q)⁻¹ • (ev n).mapMatrix P)) :
    q • (denominator (p^a) • numerator (p^(a+1))-denominator (p^(a+1)) • numerator (p^a)) =
      ((p:ℤ[X])^(3*(a+1))*denominator (p^a)*denominator (p^(a+1))) • P := by
  apply Matrix.ext
  intro i j
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℤ))).mono
  rintro _ ⟨n,rfl⟩
  change Polynomial.eval (n:ℤ) _=Polynomial.eval (n:ℤ) _
  apply Int.cast_injective (α:=ℚ)
  change ev n _=ev n _
  have e := congrArg (fun A : M ℚ => A i j) (eqn n)
  have hi := congrArg (fun A : M ℚ => A i j) (cleared_at_nat (p^(a+1)) n (pow_pos (Fact.out : p.Prime).pos _))
  have lo := congrArg (fun A : M ℚ => A i j) (cleared_at_nat (p^a) n (pow_pos (Fact.out : p.Prime).pos _))
  change ev n (denominator (p^(a+1)))*transfer p (a+1) n i j = ev n ((numerator (p^(a+1))) i j) at hi
  change ev n (denominator (p^a))*transfer p a n i j = ev n ((numerator (p^a)) i j) at lo
  change transfer p (a+1) n i j-transfer p a n i j=
    (p:ℚ)^(3*(a+1))*((ev n q)⁻¹*ev n (P i j)) at e
  field_simp [(reg n).1] at e
  simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,map_sub,map_mul,map_pow,map_natCast,←hi,←lo]
  linear_combination (norm := ring) ev n (denominator (p^a))*ev n (denominator (p^(a+1)))*e

/-- Coefficientwise cubic descent: the rational function difference has
p^(3e) times an integral polynomial numerator and a denominator that
is a polynomial unit at every p-power precision. -/
theorem relative_descent {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ℕ) :
    ∃ q : ℤ[X], UnitDen p q ∧ ∃ P : M ℤ[X],
      q • (denominator (p^a) • numerator (p^(a+1))-denominator (p^(a+1)) • numerator (p^a)) =
        ((p:ℤ[X])^(3*(a+1))*denominator (p^a)*denominator (p^(a+1))) • P := by
  obtain ⟨q,reg,unit,P,eqn⟩ := matrix_descent hp a
  exact ⟨q,unit,P,polynomial_identity a q P reg eqn⟩

#print axioms relative_descent
end AperyTowerMatrix.Fractions
