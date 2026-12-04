import AperyTowerSamples
import AperyHarmonicSums

namespace AperyTowerMatrix
open Matrix Polynomial AperyBernoulli OeisA363986Part23

/-- The ordinary-prime promotion in the matrix induction. After the
product recursion has furnished a numerator in y=pt with the old
cubic factor extracted, eleven integral orbit evaluations promote all
of its weighted coefficients by five further powers of p. -/
theorem action_sample {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a limit : ℕ)
    (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (den : ℕ → ℤ)
    (integral : ∀ n : ℕ, 1 ≤ n → n ≤ limit → ∀ i j,
      pDvdRat p 0 (normalized (n:ℚ) (p^a-1) i j))
    (repr : ∀ n : ℕ, 1 ≤ n → n ≤ limit →
      ((p:ℚ)^2*(den n:ℚ)) • (normalized (n:ℚ) (p^(a+1)-1)-normalized (n:ℚ) (p^a-1)) =
        (p:ℚ)^(3*a) • (fun i j => (((P i j).eval ((p:ℤ)*n):ℤ):ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
    ∀ i (n : ℕ), 1 ≤ n → n ≤ limit → (p:ℤ)^5 ∣ (P i 0).eval (p*(n:ℤ))*sample (p^(a+1)) n true+
      (P i 1).eval (p*(n:ℤ))*sample (p^(a+1)) n false := by
  intro i n hn hl
  let q := p^(a+1)
  let z := (P i 0).eval (p*(n:ℤ))*sample q n true+(P i 1).eval (p*(n:ℤ))*sample q n false
  have u := difference_on_orbit hp a n (integral n hn hl) i
  have v := pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) 2) (pDvdRat_of_int_zero p (den n))) u
  rw [show 2+0+3*(a+1)=3*a+5 by omega] at v
  have ident := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => (M.mulVec (orbit (q*n))) i)
    (repr n hn hl)
  simp only [smul_mulVec,Pi.smul_apply,smul_eq_mul] at ident
  rw [ident] at v
  have nz : q*n ≠ 0 := (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) hn).ne'
  have h : (p:ℤ)^(3*a+5) ∣ (p:ℤ)^(3*a)*z := by
    apply int_dvd_of_pDvdRat
    simpa [z,Int.cast_mul,Int.cast_add,Int.cast_pow,mulVec,dotProduct,Fin.sum_univ_two,
      orbit,sample,nz,mul_add,mul_assoc] using v
  rw [pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p:ℤ)≠0))).mp h

theorem promote_numerator {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) (a : ℕ)
    (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (den : ℕ → ℤ)
    (integral : ∀ n : ℕ, 1 ≤ n → n ≤ 11 → ∀ i j,
      pDvdRat p 0 (normalized (n:ℚ) (p^a-1) i j))
    (repr : ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
      ((p:ℚ)^2*(den n:ℚ)) • (normalized (n:ℚ) (p^(a+1)-1)-normalized (n:ℚ) (p^a-1)) =
        (p:ℚ)^(3*a) • (fun i j => (((P i j).eval ((p:ℤ)*n):ℤ):ℚ) : Matrix (Fin 2) (Fin 2) ℚ)) :
    ∀ i j d, (p:ℤ)^5 ∣ (P i j).coeff d * (p:ℤ)^d := by
  intro i j d
  have test := action_sample (by omega : 7 ≤ p) a 11 P den integral repr i
  have coeff := detect_weighted_coefficients hp (a+1) (P i 0) (P i 1) test d
  fin_cases j
  · exact coeff.1
  · exact coeff.2

#print axioms promote_numerator
end AperyTowerMatrix
