import Mathlib
/-!
# A363983 supercongruence

At indices divisible by p, the three binomial factors scale by Kazandzidis
congruences. At the other indices, two factors supply p^(2r). The remaining
sum gains p^r by comparing the weights within each half block and cancelling
complete inverse-square sums. Reflection gives the inverse-square cancellation
on a half block from the cancellation on a full block.

The general Kazandzidis arithmetic comes from DiscoCharlie's checked A363986
proof (lefttosolve2/open-math-agents#34346). The general scaling, cancellation
and harmonic-sum infrastructure is adapted from our A363990 and A361712
proofs (#38660 and #40199). The half-block variation and its application to
A363983 are proved below.
-/

noncomputable section

section

/-!
Arithmetic excerpt of Public34346.lean, OMA PR34346, DiscoCharlie/open-math-agents,
head 22dd6669aa8ac9cccf968efd096d475f9500cbfa, agent antigravity/Gemini4Neon.
Only general positive-top Kazandzidis arithmetic is retained; no m=2 sequence identity.
Original source and attribution remain in the adjacent Public34346.lean.
-/

namespace OeisA363986Part23
open Finset Polynomial

/-- `p^M` divides `q : ℚ` in `ℤ_{(p)}`, i.e., `q = p^M * a / b` with `0 < b` and `p ⊥ b`. -/
def pDvdRat (p M : ℕ) (q : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, 0 < b ∧ Nat.Coprime p b ∧ q = (p : ℚ) ^ M * (a : ℚ) / (b : ℚ)

lemma pDvdRat_zero (p M : ℕ) : pDvdRat p M 0 :=
  ⟨0, 1, Nat.one_pos, Nat.coprime_one_right p, by simp⟩

lemma pDvdRat_mono {p M1 M2 : ℕ} {q : ℚ} (h : M1 ≤ M2) (hq : pDvdRat p M2 q) :
    pDvdRat p M1 q := by
  rcases hq with ⟨a, b, hb, hcop, rfl⟩
  refine ⟨(p : ℤ) ^ (M2 - M1) * a, b, hb, hcop, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

lemma pDvdRat_neg {p M : ℕ} {q : ℚ} (hq : pDvdRat p M q) : pDvdRat p M (-q) := by
  rcases hq with ⟨a, b, hb, hcop, rfl⟩
  exact ⟨-a, b, hb, hcop, by push_cast; ring⟩

lemma pDvdRat_add {p M : ℕ} {q1 q2 : ℚ} (h1 : pDvdRat p M q1) (h2 : pDvdRat p M q2) :
    pDvdRat p M (q1 + q2) := by
  rcases h1 with ⟨a1, b1, hb1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, hc2, rfl⟩
  refine ⟨a1 * b2 + a2 * b1, b1 * b2, Nat.mul_pos hb1 hb2, hc1.mul_right hc2, ?_⟩
  have hb1q : (b1 : ℚ) ≠ 0 := by positivity
  have hb2q : (b2 : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma pDvdRat_sub {p M : ℕ} {q1 q2 : ℚ} (h1 : pDvdRat p M q1) (h2 : pDvdRat p M q2) :
    pDvdRat p M (q1 - q2) := by
  rw [sub_eq_add_neg]; exact pDvdRat_add h1 (pDvdRat_neg h2)

lemma pDvdRat_mul {p M1 M2 : ℕ} {q1 q2 : ℚ} (h1 : pDvdRat p M1 q1) (h2 : pDvdRat p M2 q2) :
    pDvdRat p (M1 + M2) (q1 * q2) := by
  rcases h1 with ⟨a1, b1, hb1, hc1, rfl⟩
  rcases h2 with ⟨a2, b2, hb2, hc2, rfl⟩
  refine ⟨a1 * a2, b1 * b2, Nat.mul_pos hb1 hb2, hc1.mul_right hc2, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma pDvdRat_pow {p M : ℕ} {q : ℚ} (hq : pDvdRat p M q) (k : ℕ) :
    pDvdRat p (k * M) (q ^ k) := by
  induction k with
  | zero => exact ⟨1, 1, Nat.one_pos, Nat.coprime_one_right p, by simp⟩
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact pDvdRat_mul ih hq

lemma pDvdRat_sum {ι : Type*} {s : Finset ι} {p M : ℕ} {f : ι → ℚ}
    (hf : ∀ i ∈ s, pDvdRat p M (f i)) : pDvdRat p M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pDvdRat_zero p M
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pDvdRat_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma pDvdRat_of_int {p M : ℕ} (z : ℤ) (hz : (p : ℤ) ^ M ∣ z) : pDvdRat p M (z : ℚ) := by
  rcases hz with ⟨a, rfl⟩
  exact ⟨a, 1, Nat.one_pos, Nat.coprime_one_right p, by push_cast; ring⟩

lemma pDvdRat_of_int_zero (p : ℕ) (z : ℤ) : pDvdRat p 0 (z : ℚ) :=
  pDvdRat_of_int z (by simp)

lemma pDvdRat_inv_nat {p d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime p d) :
    pDvdRat p 0 ((d : ℚ)⁻¹) :=
  ⟨1, d, hd, hcop, by push_cast; rw [pow_zero, one_mul, one_div]⟩

lemma int_dvd_of_pDvdRat {p M : ℕ} {z : ℤ} (hz : pDvdRat p M (z : ℚ)) : (p : ℤ) ^ M ∣ z := by
  rcases hz with ⟨a, b, hb, hcop, heq⟩
  have hbq : (b : ℚ) ≠ 0 := by positivity
  have hmulq : (z : ℚ) * (b : ℚ) = (p : ℚ) ^ M * (a : ℚ) := by
    rw [heq, div_mul_cancel₀ _ hbq]
  have hmul : z * (b : ℤ) = (p : ℤ) ^ M * a := by exact_mod_cast hmulq
  have hdvd : (p : ℤ) ^ M ∣ (b : ℤ) * z := ⟨a, by linarith⟩
  have hcopZ : IsCoprime ((p : ℤ) ^ M) (b : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hcop).pow_left
  exact hcopZ.dvd_of_dvd_mul_left hdvd

lemma pDvdRat_div_nat {p M d E : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hvp : padicValNat p d ≤ E) (hEM : E ≤ M) {q : ℚ} (hq : pDvdRat p M q) :
    pDvdRat p (M - E) (q / (d : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hq with ⟨a, b, hb, hcop, rfl⟩
  set v := padicValNat p d
  obtain ⟨d', hd'⟩ := pow_padicValNat_dvd (p := p) (n := d)
  have hd'_pos : 0 < d' := by
    rcases Nat.eq_zero_or_pos d' with rfl | hpos
    · simp at hd'; omega
    · exact hpos
  have hcop_d' : Nat.Coprime p d' := by
    rw [hp.coprime_iff_not_dvd]
    intro hpd'
    rcases hpd' with ⟨t, rfl⟩
    have h1 : p ^ (v + 1) ∣ d := ⟨t, by rw [hd', pow_succ]; ring⟩
    have h2 : v + 1 ≤ padicValNat p d := (padicValNat_dvd_iff_le (by omega)).mp h1
    omega
  refine ⟨(p : ℤ) ^ (E - v) * a, b * d', Nat.mul_pos hb hd'_pos, hcop.mul_right hcop_d', ?_⟩
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hd_cast : (d : ℚ) = (p : ℚ) ^ v * (d' : ℚ) := by exact_mod_cast hd'
  rw [hd_cast]
  have hexp : M = (M - E) + (E - v) + v := by omega
  push_cast
  calc (p : ℚ) ^ M * (a : ℚ) / (b : ℚ) / ((p : ℚ) ^ v * (d' : ℚ))
      = (p : ℚ) ^ ((M - E) + (E - v) + v) * (a : ℚ) / ((b : ℚ) * (d' : ℚ) * (p : ℚ) ^ v) := by
          rw [← hexp]; ring
    _ = ((p : ℚ) ^ (M - E) * ((p : ℚ) ^ (E - v) * (a : ℚ)) / ((b : ℚ) * (d' : ℚ))) *
        ((p : ℚ) ^ v / (p : ℚ) ^ v) := by rw [pow_add, pow_add]; ring
    _ = (p : ℚ) ^ (M - E) * ((p : ℚ) ^ (E - v) * (a : ℚ)) / ((b : ℚ) * (d' : ℚ)) := by
        rw [div_self (pow_ne_zero v hpq), mul_one]

/-- For `p ≥ 5` prime and `k ≥ 1`, `4 * padicValNat p k ≤ k - 1`. -/
lemma four_mul_padicValNat_le {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    4 * padicValNat p k ≤ k - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p k
  have hle : p ^ v ≤ k := Nat.le_of_dvd hk pow_padicValNat_dvd
  have h5v : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left hp5 v
  have hlin : 4 * v + 1 ≤ 5 ^ v := by
    induction v with
    | zero => norm_num
    | succ v ih =>
      rw [pow_succ]
      omega
  omega

/-- For `p ≥ 5` prime and `m : ℕ`, `4 * padicValNat p m.factorial ≤ m`. -/
lemma four_mul_padicValNat_factorial_le {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    4 * padicValNat p m.factorial ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  have h4 : 4 ≤ p - 1 := by omega
  calc 4 * padicValNat p m.factorial
      ≤ (p - 1) * padicValNat p m.factorial := Nat.mul_le_mul_right _ h4
    _ = m - (p.digits m).sum := h
    _ ≤ m := Nat.sub_le _ _

/-- Truncated logarithm `∑_{k=1}^M (-1)^{k-1} u^k / k`. -/
def truncLog (M : ℕ) (u : ℚ) : ℚ :=
  ∑ k ∈ Icc 1 M, (-1 : ℚ) ^ (k - 1) * u ^ k / (k : ℚ)

lemma poly_coeff_pDvdRat_mul {p : ℕ} {P Q : ℚ[X]}
    (hP : ∀ i, pDvdRat p (2 * i) (P.coeff i))
    (hQ : ∀ i, pDvdRat p (2 * i) (Q.coeff i)) :
    ∀ j, pDvdRat p (2 * j) ((P * Q).coeff j) := by
  intro j
  rw [Polynomial.coeff_mul]
  refine pDvdRat_sum (fun x hx => ?_)
  have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hm := pDvdRat_mul (hP x.1) (hQ x.2)
  rwa [show 2 * x.1 + 2 * x.2 = 2 * j by omega] at hm

lemma poly_coeff_pDvdRat_pow {p : ℕ} {P : ℚ[X]}
    (hP : ∀ i, pDvdRat p (2 * i) (P.coeff i)) (k : ℕ) :
    ∀ j, pDvdRat p (2 * j) ((P ^ k).coeff j) := by
  induction k with
  | zero =>
    intro j
    rcases j with _ | j
    · simp; exact pDvdRat_of_int_zero p 1
    · rw [pow_zero, Polynomial.coeff_one]; simp [pDvdRat_zero]
  | succ k ih =>
    rw [pow_succ]
    exact poly_coeff_pDvdRat_mul ih hP

lemma coeff_zero_of_mul_unit_const {H P : ℚ[X]} (hH0 : H.coeff 0 = 1) (M : ℕ)
    (hHP : ∀ j < M, (H * P).coeff j = 0) : ∀ j < M, P.coeff j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have h0 := hHP j hj
    rw [Polynomial.coeff_mul] at h0
    have hsplit : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, H.coeff x.1 * P.coeff x.2 =
        H.coeff 0 * P.coeff j := by
      rw [Finset.sum_eq_single (0, j)]
      · intro x hx hne
        have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        have hlt : x.2 < j := by
          by_contra hge
          have h2 : x.2 = j := by omega
          have h1 : x.1 = 0 := by omega
          exact hne (Prod.ext h1 h2)
        rw [ih x.2 hlt (lt_trans hlt hj), mul_zero]
      · intro hnot
        exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)) hnot
    rw [hsplit, hH0, one_mul] at h0
    exact h0

lemma natDegree_finset_sum_le {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

lemma nat_coprime_prod_right {ι : Type*} {s : Finset ι} {p : ℕ} {f : ι → ℕ}
    (hf : ∀ i ∈ s, Nat.Coprime p (f i)) : Nat.Coprime p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul_right
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma truncLog_mul {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {u v : ℚ}
    (hu : pDvdRat p 2 u) (hv : pDvdRat p 2 v) :
    pDvdRat p M (truncLog M (u + v + u * v) - truncLog M u - truncLog M v) := by
  let A : ℚ[X] := C (u + v) * X + C (u * v) * X ^ 2
  let Bu : ℚ[X] := C u * X
  let Bv : ℚ[X] := C v * X
  let G : ℚ[X] := ∑ k ∈ Icc 1 M,
    C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (A ^ k - Bu ^ k - Bv ^ k)
  have hGeval1 : G.eval 1 = truncLog M (u + v + u * v) - truncLog M u - truncLog M v := by
    simp only [G, truncLog, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_pow, A, Bu, Bv,
      eval_add, eval_X, one_pow, mul_one]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  have hG0 : G.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    dsimp only [G]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hne : k ≠ 0 := by omega
    simp [A, Bu, Bv, zero_pow hne]
  -- Derivative identity: (1 + Bu) * (1 + Bv) * G.derivative is divisible by X^M!
  have hderiv_pow : ∀ (P : ℚ[X]),
      (1 + P) * (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * P ^ (k - 1) * P.derivative) =
        P.derivative * (1 - (-P) ^ M) := by
    intro P
    have hsum : (1 + P) * (∑ k ∈ Icc 1 M, (-P) ^ (k - 1)) = 1 - (-P) ^ M := by
      have hgeom := geom_sum_mul (-P) M
      have hre : ∑ k ∈ Icc 1 M, (-P) ^ (k - 1) = ∑ i ∈ range M, (-P) ^ i := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
        · intro i hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hi; omega⟩, by omega⟩
        · intro k _; rfl
      rw [hre]
      linear_combination -hgeom
    have hrew : ∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * P ^ (k - 1) * P.derivative =
        (∑ k ∈ Icc 1 M, (-P) ^ (k - 1)) * P.derivative := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hc : C ((-1 : ℚ) ^ (k - 1)) * P ^ (k - 1) = (-P) ^ (k - 1) := by
        rw [map_pow, map_neg, map_one, ← mul_pow]; simp
      rw [hc]
    rw [hrew, ← mul_assoc, hsum]
    ring
  have hGderiv : G.derivative =
      (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * A ^ (k - 1) * A.derivative) -
      (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bu ^ (k - 1) * Bu.derivative) -
      (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bv ^ (k - 1) * Bv.derivative) := by
    simp only [G, derivative_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkq : (k : ℚ) ≠ 0 := by positivity
    rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_sub,
      derivative_pow, derivative_pow, derivative_pow]
    have hcancel : C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X]) = C ((-1 : ℚ) ^ (k - 1)) := by
      rw [← map_natCast C, ← map_mul, div_mul_cancel₀ _ hkq]
    calc C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) *
          ((k : ℚ[X]) * A ^ (k - 1) * A.derivative -
           (k : ℚ[X]) * Bu ^ (k - 1) * Bu.derivative -
           (k : ℚ[X]) * Bv ^ (k - 1) * Bv.derivative)
        = (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * A ^ (k - 1) * A.derivative -
          (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * Bu ^ (k - 1) * Bu.derivative -
          (C ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (k : ℚ[X])) * Bv ^ (k - 1) * Bv.derivative := by ring
      _ = C ((-1 : ℚ) ^ (k - 1)) * A ^ (k - 1) * A.derivative -
          C ((-1 : ℚ) ^ (k - 1)) * Bu ^ (k - 1) * Bu.derivative -
          C ((-1 : ℚ) ^ (k - 1)) * Bv ^ (k - 1) * Bv.derivative := by rw [hcancel]
  have h1A : 1 + A = (1 + Bu) * (1 + Bv) := by
    simp only [A, Bu, Bv, map_add, map_mul]; ring
  have hAderiv : A.derivative = Bu.derivative * (1 + Bv) + Bv.derivative * (1 + Bu) := by
    simp only [A, Bu, Bv, derivative_mul, derivative_C, derivative_X,
      derivative_pow, map_add, map_mul, map_natCast]
    ring
  have hH_mul : ((1 + Bu) * (1 + Bv)) * G.derivative =
      -(A.derivative * (-A) ^ M) + (1 + Bv) * (Bu.derivative * (-Bu) ^ M) +
      (1 + Bu) * (Bv.derivative * (-Bv) ^ M) := by
    rw [hGderiv, mul_sub, mul_sub]
    have t1 : (1 + Bu) * (1 + Bv) *
        (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * A ^ (k - 1) * A.derivative) =
        A.derivative * (1 - (-A) ^ M) := by rw [← h1A, hderiv_pow A]
    have t2 : (1 + Bu) * (1 + Bv) *
        (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bu ^ (k - 1) * Bu.derivative) =
        (1 + Bv) * (Bu.derivative * (1 - (-Bu) ^ M)) := by
      rw [mul_comm (1 + Bu) (1 + Bv), mul_assoc, hderiv_pow Bu]
    have t3 : (1 + Bu) * (1 + Bv) *
        (∑ k ∈ Icc 1 M, C ((-1 : ℚ) ^ (k - 1)) * Bv ^ (k - 1) * Bv.derivative) =
        (1 + Bu) * (Bv.derivative * (1 - (-Bv) ^ M)) := by
      rw [mul_assoc, hderiv_pow Bv]
    rw [t1, t2, t3, hAderiv]
    ring
  have hXdvd_A : X ∣ A := ⟨C (u + v) + C (u * v) * X, by simp only [A]; ring⟩
  have hXdvd_Bu : X ∣ Bu := ⟨C u, by simp only [Bu]; ring⟩
  have hXdvd_Bv : X ∣ Bv := ⟨C v, by simp only [Bv]; ring⟩
  have hXM_dvd : X ^ M ∣ ((1 + Bu) * (1 + Bv)) * G.derivative := by
    rw [hH_mul]
    have d1 : X ^ M ∣ (-A) ^ M := pow_dvd_pow_of_dvd (dvd_neg.mpr hXdvd_A) M
    have d2 : X ^ M ∣ (-Bu) ^ M := pow_dvd_pow_of_dvd (dvd_neg.mpr hXdvd_Bu) M
    have d3 : X ^ M ∣ (-Bv) ^ M := pow_dvd_pow_of_dvd (dvd_neg.mpr hXdvd_Bv) M
    exact dvd_add (dvd_add (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d2 _) _))
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right d3 _) _)
  have hH0 : ((1 + Bu) * (1 + Bv)).coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]; simp [Bu, Bv]
  have hGd_zero : ∀ j < M, G.derivative.coeff j = 0 := by
    refine coeff_zero_of_mul_unit_const hH0 M (fun j hj => ?_)
    rcases hXM_dvd with ⟨Q, hQ⟩
    rw [hQ, coeff_X_pow_mul']
    simp [Nat.not_le.mpr hj]
  have hG_coeff_zero : ∀ j ≤ M, G.coeff j = 0 := by
    intro j hj
    rcases j with _ | j
    · exact hG0
    · have h1 := hGd_zero j (by omega)
      rw [coeff_derivative] at h1
      have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h1).resolve_right (by push_cast at hne ⊢; exact hne)
  have hGdeg : G.natDegree ≤ 2 * M := by
    have hdegA : A.natDegree ≤ 2 := by
      calc A.natDegree ≤ max (C (u + v) * X).natDegree (C (u * v) * X ^ 2).natDegree := natDegree_add_le _ _
        _ ≤ max (0 + 1) (0 + 2) := by
          gcongr
          · exact natDegree_C_mul_le _ _ |>.trans (by simp)
          · exact natDegree_C_mul_le _ _ |>.trans (by simp)
        _ = 2 := by norm_num
    have hdegBu : Bu.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    have hdegBv : Bv.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    refine natDegree_finset_sum_le (Icc 1 M) _ (2 * M) (fun k hk => ?_)
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_pow_le).trans (by nlinarith)
    · exact (natDegree_pow_le).trans (by nlinarith)
    · exact (natDegree_pow_le).trans (by nlinarith)
  rw [← hGeval1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hGdeg)]
  simp only [one_pow, mul_one]
  refine pDvdRat_sum (fun j hj => ?_)
  by_cases hjM : j ≤ M
  · rw [hG_coeff_zero j hjM]; exact pDvdRat_zero p M
  · have hjgt : M < j := Nat.lt_of_not_ge hjM
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_sub]
    refine pDvdRat_sum (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkM : k ≤ M := (Finset.mem_Icc.mp hk).2
    have hBu0 : (Bu ^ k).coeff j = 0 := by
      have hdeg : (Bu ^ k).natDegree ≤ k :=
        (natDegree_pow_le).trans (by have : Bu.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp); nlinarith)
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_le_of_lt hkM hjgt))
    have hBv0 : (Bv ^ k).coeff j = 0 := by
      have hdeg : (Bv ^ k).natDegree ≤ k :=
        (natDegree_pow_le).trans (by have : Bv.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp); nlinarith)
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (lt_of_le_of_lt hkM hjgt))
    rw [hBu0, hBv0, sub_zero, sub_zero]
    have hAcoeff : ∀ i, pDvdRat p (2 * i) (A.coeff i) := by
      intro i
      rcases i with _ | _ | _ | i
      · have : A.coeff 0 = 0 := by simp [A]
        rw [this]; exact pDvdRat_zero p 0
      · have : A.coeff 1 = u + v := by
          simp only [A, coeff_add, coeff_C_mul, coeff_X_one, coeff_X_pow]
          norm_num
        rw [this]; exact pDvdRat_add hu hv
      · have : A.coeff 2 = u * v := by
          simp only [A, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
          norm_num
        rw [this]; exact pDvdRat_mul hu hv
      · have hdeg : A.natDegree ≤ 2 := by
          calc A.natDegree ≤ max (C (u + v) * X).natDegree (C (u * v) * X ^ 2).natDegree := natDegree_add_le _ _
            _ ≤ max 1 2 := max_le_max ((natDegree_C_mul_le _ _).trans (by simp)) ((natDegree_C_mul_le _ _).trans (by simp))
            _ = 2 := by norm_num
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact pDvdRat_zero p _
    have hAkj : pDvdRat p (2 * j) ((A ^ k).coeff j) := poly_coeff_pDvdRat_pow hAcoeff k j
    have hvp : padicValNat p k ≤ j := by
      have h4 := four_mul_padicValNat_le hp hp5 hk1
      omega
    have hdiv := pDvdRat_div_nat hp (by omega : 0 < k) hvp (by omega : j ≤ 0 + 2 * j)
      (pDvdRat_mul (pDvdRat_of_int_zero p ((-1 : ℤ) ^ (k - 1))) hAkj)
    have hrew : ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) * (A ^ k).coeff j =
        ((((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) * (A ^ k).coeff j) / (k : ℚ) := by push_cast; ring
    rw [hrew]
    exact pDvdRat_mono (by omega : M ≤ 0 + 2 * j - j) hdiv

lemma truncLog_prod {ι : Type*} (s : Finset ι) {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (u : ι → ℚ) (hu : ∀ i ∈ s, pDvdRat p 2 (u i)) :
    pDvdRat p 2 ((∏ i ∈ s, (1 + u i)) - 1) ∧
    pDvdRat p M (truncLog M ((∏ i ∈ s, (1 + u i)) - 1) - ∑ i ∈ s, truncLog M (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using pDvdRat_zero p 2, ?_⟩
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, sub_zero]
    have h0 : truncLog M 0 = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [zero_pow (by omega : k ≠ 0), mul_zero, zero_div]
    rw [h0]; exact pDvdRat_zero p M
  | insert a s ha ih =>
    have hua : pDvdRat p 2 (u a) := hu a (Finset.mem_insert_self a s)
    obtain ⟨hP2, hPlog⟩ := ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))
    set v := (∏ i ∈ s, (1 + u i)) - 1
    have hprod : (∏ i ∈ insert a s, (1 + u i)) - 1 = u a + v + u a * v := by
      rw [Finset.prod_insert ha]
      have : ∏ i ∈ s, (1 + u i) = 1 + v := by simp [v]
      rw [this]; ring
    rw [hprod, Finset.sum_insert ha]
    refine ⟨pDvdRat_add (pDvdRat_add hua hP2) (pDvdRat_mono (by omega : 2 ≤ 2 + 2) (pDvdRat_mul hua hP2)), ?_⟩
    have hstep := truncLog_mul (M := M) hp hp5 hua hP2
    have hcomb := pDvdRat_add hstep hPlog
    convert hcomb using 1
    ring

lemma truncLog_inj {p M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {w : ℚ}
    (hw2 : pDvdRat p 2 w) (hlog : pDvdRat p M (truncLog M w)) : pDvdRat p M w := by
  by_cases hM2 : M ≤ 2
  · exact pDvdRat_mono hM2 hw2
  · have hstep : ∀ t : ℕ, 2 ≤ t → t ≤ M → pDvdRat p t w := by
      intro t ht2 htM
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases h2 : t + 1 ≤ 2
        · exact pDvdRat_mono h2 hw2
        · have ht : pDvdRat p t w := ih (by omega) (by omega)
          have hlog' : pDvdRat p (t + 1) (truncLog M w) := pDvdRat_mono htM hlog
          have htail : pDvdRat p (t + 1) (∑ k ∈ Icc 2 M, (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ)) := by
            refine pDvdRat_sum (fun k hk => ?_)
            have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
            have hwk : pDvdRat p (k * t) (w ^ k) := pDvdRat_pow ht k
            have hvp : padicValNat p k ≤ k - 1 := by
              have h4 := four_mul_padicValNat_le hp hp5 (by omega : 1 ≤ k)
              omega
            have ht_ge2 : 2 ≤ t := by omega
            have hkt : k + t ≤ k * t := by nlinarith
            have hdiv := pDvdRat_div_nat hp (by omega : 0 < k) hvp (by omega : k - 1 ≤ 0 + k * t)
              (pDvdRat_mul (pDvdRat_of_int_zero p ((-1 : ℤ) ^ (k - 1))) hwk)
            have hrew : (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ) =
                ((((-1 : ℤ) ^ (k - 1) : ℤ) : ℚ) * w ^ k) / (k : ℚ) := by push_cast; ring
            rw [hrew]
            exact pDvdRat_mono (by omega : t + 1 ≤ 0 + k * t - (k - 1)) hdiv
          have hsplit : truncLog M w = w + ∑ k ∈ Icc 2 M, (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ) := by
            unfold truncLog
            have hIcc : Icc 1 M = insert 1 (Icc 2 M) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            simp
          have hw_eq : w = truncLog M w - ∑ k ∈ Icc 2 M, (-1 : ℚ) ^ (k - 1) * w ^ k / (k : ℚ) := by
            linarith
          rw [hw_eq]
          exact pDvdRat_sub hlog' htail
    exact hstep M (by omega) le_rfl

/-- Integer-scaled Faulhaber polynomial: `(faulhaberInt d).eval (B : ℤ) = (d+1)! * ∑_{j<B} j^d`. -/
noncomputable def faulhaberInt : ℕ → ℤ[X]
  | 0 => X
  | d + 1 =>
    C ((d + 1).factorial : ℤ) * X ^ (d + 2) -
    ∑ m ∈ (range (d + 1)).attach,
      C (((d + 2).choose m.1 * ((d + 1).factorial / (m.1 + 1).factorial) : ℕ) : ℤ) *
        faulhaberInt m.1
termination_by d => d
decreasing_by
  exact Finset.mem_range.mp m.2

lemma faulhaberInt_eval (d B : ℕ) :
    (faulhaberInt d).eval (B : ℤ) = ((d + 1).factorial : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _ | d
    · simp [faulhaberInt]
    · rw [faulhaberInt]
      simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_finsetSum]
      have htel : (B : ℤ) ^ (d + 2) = ∑ j ∈ range B, ((j + 1 : ℤ) ^ (d + 2) - (j : ℤ) ^ (d + 2)) := by
        have hgen : ∀ B' : ℕ, (B' : ℤ) ^ (d + 2) =
            ∑ j ∈ range B', ((j + 1 : ℤ) ^ (d + 2) - (j : ℤ) ^ (d + 2)) := by
          intro B'
          induction B' with
          | zero => simp
          | succ B' ihB =>
            rw [Finset.sum_range_succ, ← ihB]
            push_cast; ring
        exact hgen B
      have hexp : ∀ j : ℕ, (j + 1 : ℤ) ^ (d + 2) - (j : ℤ) ^ (d + 2) =
          ((d + 2 : ℕ) : ℤ) * (j : ℤ) ^ (d + 1) +
          ∑ m ∈ range (d + 1), ((d + 2).choose m : ℤ) * (j : ℤ) ^ m := by
        intro j
        rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one]
        have hch : (d + 2).choose (d + 1) = d + 2 := by
          rw [← Nat.choose_symm (by omega : d + 1 ≤ d + 2)]
          simp
        rw [hch]; ring
      have hsum_tel : (B : ℤ) ^ (d + 2) =
          ((d + 2 : ℕ) : ℤ) * (∑ j ∈ range B, (j : ℤ) ^ (d + 1)) +
          ∑ m ∈ range (d + 1), ((d + 2).choose m : ℤ) * (∑ j ∈ range B, (j : ℤ) ^ m) := by
        rw [htel, Finset.sum_congr rfl (fun j _ => hexp j), Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [← Finset.mul_sum]
      have hmul_tel := congrArg (fun z : ℤ => ((d + 1).factorial : ℤ) * z) hsum_tel
      have hfac : ((d + 1).factorial : ℤ) * ((d + 2 : ℕ) : ℤ) = ((d + 2).factorial : ℤ) := by
        have hnat : (d + 2).factorial = (d + 2) * (d + 1).factorial := Nat.factorial_succ (d + 1)
        rw [hnat]
        push_cast; ring
      rw [mul_add, ← mul_assoc, hfac] at hmul_tel
      have hmul_rhs : ((d + 1).factorial : ℤ) *
          ∑ m ∈ range (d + 1), ((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m =
          ∑ m ∈ range (d + 1), ((d + 1).factorial : ℤ) *
            (((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m) :=
        Finset.mul_sum _ _ _
      rw [hmul_rhs] at hmul_tel
      have hih_sum : ∑ m ∈ (range (d + 1)).attach,
          (((d + 2).choose m.1 * ((d + 1).factorial / (m.1 + 1).factorial) : ℕ) : ℤ) *
            (faulhaberInt m.1).eval (B : ℤ) =
          ∑ m ∈ range (d + 1), ((d + 1).factorial : ℤ) *
            (((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m) := by
        have hstep : ∑ m ∈ (range (d + 1)).attach,
            (((d + 2).choose m.1 * ((d + 1).factorial / (m.1 + 1).factorial) : ℕ) : ℤ) *
              (faulhaberInt m.1).eval (B : ℤ) =
            ∑ m ∈ (range (d + 1)).attach, ((d + 1).factorial : ℤ) *
              (((d + 2).choose m.1 : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m.1) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          have hmd : m.1 < d + 1 := Finset.mem_range.mp m.2
          rw [ih m.1 hmd]
          have hdvd : (m.1 + 1).factorial ∣ (d + 1).factorial := Nat.factorial_dvd_factorial (by omega)
          have hdiv : ((d + 1).factorial / (m.1 + 1).factorial : ℕ) * (m.1 + 1).factorial = (d + 1).factorial :=
            Nat.div_mul_cancel hdvd
          have hdivZ : (((d + 1).factorial / (m.1 + 1).factorial : ℕ) : ℤ) * ((m.1 + 1).factorial : ℤ) =
              ((d + 1).factorial : ℤ) := by exact_mod_cast hdiv
          rw [Nat.cast_mul]
          linear_combination ((d + 2).choose m.1 : ℤ) * (∑ j ∈ range B, (j : ℤ) ^ m.1) * hdivZ
        rw [hstep, Finset.sum_attach (range (d + 1)) (fun m =>
          ((d + 1).factorial : ℤ) * (((d + 2).choose m : ℤ) * ∑ j ∈ range B, (j : ℤ) ^ m))]
      rw [hih_sum]
      linarith

lemma faulhaberInt_eval_zero (d : ℕ) : (faulhaberInt d).eval 0 = 0 := by
  have := faulhaberInt_eval d 0
  simpa using this

/-- Power-sum divisibility: `B * D * (B + D)` divides `(2k+1)! * S_k(B, D)` in `ℤ`. -/
lemma power_sum_dvd (k B D : ℕ) :
    ((B * D * (B + D) : ℕ) : ℤ) ∣
      ((2 * k + 1).factorial : ℤ) *
        ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                        ((j : ℤ) * ((j : ℤ) + 1)) ^ k) := by
  -- Inner polynomial ring `ℤ[X]` represents variable `B`; outer `Polynomial (ℤ[X])` represents `D`.
  -- Auxiliary `Q : Polynomial (ℤ[X])` where inner `ℤ[X]` is `D` and outer `X` is `j`:
  let Q : Polynomial (ℤ[X]) :=
    ((C (X : ℤ[X]) + X) * (C (X : ℤ[X]) + X + 1)) ^ k - (X * (X + 1)) ^ k
  have hQdeg : Q.natDegree ≤ 2 * k := by
    have hd1 : ((C (X : ℤ[X]) + X) * (C (X : ℤ[X]) + X + 1)).natDegree ≤ 2 := by
      have h1 : (C (X : ℤ[X]) + X).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
      have h2 : (C (X : ℤ[X]) + X + 1).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le h1 (by simp))
      exact natDegree_mul_le.trans (by omega)
    have hd2 : ((X : Polynomial (ℤ[X])) * (X + 1)).natDegree ≤ 2 := by
      have hX : (X : Polynomial (ℤ[X])).natDegree ≤ 1 := natDegree_X_le
      have h1 : ((X : Polynomial (ℤ[X])) + 1).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le hX (by simp))
      exact natDegree_mul_le.trans (by omega)
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (by nlinarith))
      (natDegree_pow_le.trans (by nlinarith)))
  let Fsc : ℕ → ℤ[X] := fun m =>
    C (((2 * k + 1).factorial / (m + 1).factorial : ℕ) : ℤ) * faulhaberInt m
  let P_BD : Polynomial (ℤ[X]) :=
    ∑ m ∈ range (2 * k + 1), (Q.coeff m).map C * C (Fsc m)
  have hFsc_eval : ∀ m ∈ range (2 * k + 1), ∀ b : ℕ,
      (Fsc m).eval (b : ℤ) = ((2 * k + 1).factorial : ℤ) * ∑ j ∈ range b, (j : ℤ) ^ m := by
    intro m hm b
    have hmk : m ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Fsc, eval_mul, eval_C, faulhaberInt_eval]
    have hdvd : (m + 1).factorial ∣ (2 * k + 1).factorial := Nat.factorial_dvd_factorial (by omega)
    have hdiv : ((2 * k + 1).factorial / (m + 1).factorial : ℕ) * (m + 1).factorial =
        (2 * k + 1).factorial := Nat.div_mul_cancel hdvd
    have hdivZ : (((2 * k + 1).factorial / (m + 1).factorial : ℕ) : ℤ) * ((m + 1).factorial : ℤ) =
        ((2 * k + 1).factorial : ℤ) := by exact_mod_cast hdiv
    rw [← mul_assoc, hdivZ]
  have hP_eval : ∀ (b : ℕ) (d : ℤ),
      (P_BD.eval (C d)).eval (b : ℤ) =
        ((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range b, (((d + (j : ℤ)) * (d + (j : ℤ) + 1)) ^ k - ((j : ℤ) * ((j : ℤ) + 1)) ^ k) := by
    intro b d
    have hmap_eval : ∀ (f : ℤ[X]), (f.map (C : ℤ →+* ℤ[X])).eval (C d) = C (f.eval d) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq => rw [Polynomial.map_add, eval_add, ihp, ihq, eval_add, map_add]
      | monomial m c => simp
    have hlhs : (P_BD.eval (C d)).eval (b : ℤ) =
        ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (Fsc m).eval (b : ℤ) := by
      simp only [P_BD, eval_finsetSum, eval_mul, eval_C, hmap_eval]
    rw [hlhs]
    have h2 : ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (Fsc m).eval (b : ℤ) =
        ((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range b, ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (j : ℤ) ^ m := by
      rw [Finset.mul_sum]
      have hinner : ∑ j ∈ range b, ((2 * k + 1).factorial : ℤ) *
          ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (j : ℤ) ^ m =
          ∑ j ∈ range b, ∑ m ∈ range (2 * k + 1),
            ((2 * k + 1).factorial : ℤ) * ((Q.coeff m).eval d * (j : ℤ) ^ m) :=
        Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
      rw [hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [hFsc_eval m hm b, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [h2]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hdeg_map : (Q.map (evalRingHom d)).natDegree ≤ 2 * k :=
      natDegree_map_le.trans hQdeg
    have hq_sum : ∑ m ∈ range (2 * k + 1), (Q.coeff m).eval d * (j : ℤ) ^ m =
        (Q.map (evalRingHom d)).eval (j : ℤ) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map)]
      refine Finset.sum_congr rfl (fun m _ => by
        rw [coeff_map]; rfl)
    rw [hq_sum]
    simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, eval_sub, eval_pow, eval_mul,
      eval_add, eval_C, eval_X, eval_one]
    change (((X : ℤ[X]).eval d + (j : ℤ)) * ((X : ℤ[X]).eval d + (j : ℤ) + 1)) ^ k -
        ((j : ℤ) * ((j : ℤ) + 1)) ^ k = _
    simp
  -- Factor 1: X ∣ P_BD (since P_BD.eval 0 = 0)
  have hzero_of_nat : ∀ f : ℤ[X], (∀ b : ℕ, 1 ≤ b → f.eval (b : ℤ) = 0) → f = 0 := by
    intro f hf
    by_contra hne
    have hsub : (range (f.natDegree + 1)).image (fun b : ℕ => ((b + 1 : ℕ) : ℤ)) ⊆ f.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hf (b + 1) (by omega)
    have hinj : Function.Injective (fun b : ℕ => ((b + 1 : ℕ) : ℤ)) := fun a b h => by
      have := Int.ofNat.inj h; omega
    have hcard1 : ((range (f.natDegree + 1)).image (fun b : ℕ => ((b + 1 : ℕ) : ℤ))).card = f.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcard2 : f.roots.toFinset.card ≤ f.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)
    have := Finset.card_le_card hsub
    omega
  have hP_eval0 : P_BD.eval 0 = 0 := by
    apply hzero_of_nat
    intro b _
    simpa using hP_eval b 0
  obtain ⟨P1, hP1⟩ : X ∣ P_BD := by
    rw [show (X : Polynomial (ℤ[X])) = X - C 0 by simp, Polynomial.dvd_iff_isRoot]
    exact hP_eval0
  -- Factor 2: (X + C X) ∣ P1 (since P1.eval (-X) = 0; note `-X : ℤ[X]` is the element of the base ring!)
  have hP1_root : P1.eval (-X : ℤ[X]) = 0 := by
    apply hzero_of_nat
    intro b hb
    have h1 := hP_eval b (-(b : ℤ))
    have hsym : ∑ j ∈ range b, (((-(b : ℤ) + (j : ℤ)) * (-(b : ℤ) + (j : ℤ) + 1)) ^ k -
        ((j : ℤ) * ((j : ℤ) + 1)) ^ k) = 0 := by
      rw [Finset.sum_sub_distrib]
      have href := Finset.sum_range_reflect (fun j => ((j : ℤ) * ((j : ℤ) + 1)) ^ k) b
      have heq : ∑ j ∈ range b, ((-(b : ℤ) + (j : ℤ)) * (-(b : ℤ) + (j : ℤ) + 1)) ^ k =
          ∑ j ∈ range b, (((b - 1 - j : ℕ) : ℤ) * (((b - 1 - j : ℕ) : ℤ) + 1)) ^ k := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hjb : j ≤ b - 1 := by rw [Finset.mem_range] at hj; omega
        have hsub : ((b - 1 - j : ℕ) : ℤ) = (b : ℤ) - 1 - (j : ℤ) := by omega
        rw [hsub]; congr 1; ring
      rw [heq, href, sub_self]
    rw [hsym, mul_zero] at h1
    have hev_neg : ∀ R : Polynomial (ℤ[X]), (R.eval (-X : ℤ[X])).eval (b : ℤ) =
        (R.eval (C (-(b : ℤ)))).eval (b : ℤ) := by
      intro R
      induction R using Polynomial.induction_on' with
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial m c =>
        simp only [eval_monomial, eval_mul, eval_pow, eval_neg, eval_C, eval_X]
    have h2 : (P_BD.eval (-X : ℤ[X])).eval (b : ℤ) = 0 := by rw [hev_neg, h1]
    rw [hP1, eval_mul, eval_X, eval_mul, eval_neg, eval_X] at h2
    have hbne : -(b : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h2).resolve_left hbne
  obtain ⟨P2, hP2⟩ : (X - C (-X : ℤ[X]) : Polynomial (ℤ[X])) ∣ P1 := by
    rw [Polynomial.dvd_iff_isRoot]
    exact hP1_root
  -- Factor 3: C X ∣ P2 (since evaluating inner B = 0 gives P_BD.map (evalRingHom 0) = 0!)
  have hP_map0 : P_BD.map (evalRingHom (0 : ℤ)) = 0 := by
    simp only [P_BD, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    have hF0 : (evalRingHom (0 : ℤ)) (Fsc m) = 0 := by
      change (Fsc m).eval 0 = 0
      simp [Fsc, faulhaberInt_eval_zero]
    rw [hF0, map_zero, mul_zero]
  have hP2_map0 : P2.map (evalRingHom (0 : ℤ)) = 0 := by
    have h1 := hP_map0
    rw [hP1, hP2, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C] at h1
    have h0neg : (evalRingHom (0 : ℤ)) (-X : ℤ[X]) = 0 := by
      change (-X : ℤ[X]).eval 0 = 0; simp
    rw [h0neg, map_zero, sub_zero] at h1
    have hX2 : (X : ℤ[X]) * (X : ℤ[X]) ≠ 0 := mul_ne_zero X_ne_zero X_ne_zero
    rw [← mul_assoc] at h1
    exact (mul_eq_zero.mp h1).resolve_left hX2
  have hP2_coeff0 : ∀ m, (X : ℤ[X]) ∣ P2.coeff m := by
    intro m
    rw [show (X : ℤ[X]) = X - C 0 by simp, Polynomial.dvd_iff_isRoot]
    have h := congrArg (fun f : ℤ[X] => f.coeff m) hP2_map0
    rw [coeff_map, coeff_zero] at h
    exact h
  -- Write P2 = C X * P3 by dividing each coefficient by X (via P2 = ∑ m, C (P2.coeff m) * X^m)
  have hCX_dvd_P2 : C (X : ℤ[X]) ∣ P2 := by
    rw [Polynomial.as_sum_range_C_mul_X_pow P2]
    refine Finset.dvd_sum (fun m _ => ?_)
    obtain ⟨q, hq⟩ := hP2_coeff0 m
    refine ⟨C q * X ^ m, ?_⟩
    rw [hq, map_mul, mul_assoc]
  obtain ⟨P3, hP3⟩ := hCX_dvd_P2
  -- Now evaluate P_BD = X * ((X - C (-X)) * (C X * P3)) at outer D and inner B!
  have hfinal := hP_eval B (D : ℤ)
  rw [hP1, hP2, hP3] at hfinal
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add, eval_add] at hfinal
  refine ⟨(P3.eval (C (D : ℤ))).eval (B : ℤ), ?_⟩
  push_cast
  linarith

/-- For prime `p ≥ 5`, `p` divides the numerator of `∑_{i=1}^{(p-1)/2} (i*(p-i))⁻¹` in `ℤ_{(p)}`. -/
lemma half_sum_inv_p_dvd {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    pDvdRat p 1 (∑ i ∈ Icc 1 ((p - 1) / 2), (((i * (p - i) : ℕ) : ℚ)⁻¹)) := by
  have : Fact p.Prime := ⟨hp⟩
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  -- Common denominator P = ∏ i ∈ Icc 1 h, (i * (p - i))
  set P : ℕ := ∏ i ∈ Icc 1 h, (i * (p - i))
  have hP_pos : 0 < P := Finset.prod_pos (fun i hi => by
    have := Finset.mem_Icc.mp hi; exact Nat.mul_pos (by omega) (by omega))
  have hP_cop : Nat.Coprime p P := by
    refine nat_coprime_prod_right (fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hc1 : Nat.Coprime p i := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have hc2 : Nat.Coprime p (p - i) := (hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact hc1.mul_right hc2
  -- Numerator N = ∑ i ∈ Icc 1 h, P / (i * (p - i))
  set N : ℕ := ∑ i ∈ Icc 1 h, P / (i * (p - i))
  have hsum_eq : ∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) = (N : ℚ) / (P : ℚ) := by
    have hPq : (P : ℚ) ≠ 0 := by positivity
    rw [eq_div_iff hPq, Finset.sum_mul]
    simp only [N, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hdvd : i * (p - i) ∣ P := Finset.dvd_prod_of_mem _ hi
    have hpos : 0 < i * (p - i) := by have := Finset.mem_Icc.mp hi; exact Nat.mul_pos (by omega) (by omega)
    have hmul : (P / (i * (p - i)) : ℕ) * (i * (p - i)) = P := Nat.div_mul_cancel hdvd
    have hmulq : ((P / (i * (p - i)) : ℕ) : ℚ) * ((i * (p - i) : ℕ) : ℚ) = (P : ℚ) := by exact_mod_cast hmul
    rw [← hmulq]
    have hne : ((i * (p - i) : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  -- Show p ∣ N by working in ZMod p (which is a Field)!
  have hp_dvd_N : p ∣ N := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hPz : (P : ZMod p) ≠ 0 := by
      intro h0
      have hd : p ∣ P := (ZMod.natCast_eq_zero_iff P p).mp h0
      have h1 : p ∣ Nat.gcd p P := Nat.dvd_gcd dvd_rfl hd
      rw [hP_cop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hNz : (N : ZMod p) = (P : ZMod p) * ∑ i ∈ Icc 1 h, -((i : ZMod p) ^ 2)⁻¹ := by
      simp only [N, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      have hiz : (i : ZMod p) ≠ 0 := by
        intro h0
        have := (ZMod.natCast_eq_zero_iff i p).mp h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) this
      have hpiz : ((i * (p - i) : ℕ) : ZMod p) = -((i : ZMod p) ^ 2) := by
        have hsub : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
          have h1 : ((p - i : ℕ) : ZMod p) + (i : ZMod p) = (p : ZMod p) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
          rw [ZMod.natCast_self] at h1
          exact eq_neg_of_add_eq_zero_left h1
        rw [Nat.cast_mul, hsub]; ring
      have hdvd : i * (p - i) ∣ P := Finset.dvd_prod_of_mem _ hi
      have hmul : ((P / (i * (p - i)) : ℕ) : ZMod p) * ((i * (p - i) : ℕ) : ZMod p) = (P : ZMod p) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      rw [hpiz] at hmul
      have hsqne : -((i : ZMod p) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hiz)
      calc ((P / (i * (p - i)) : ℕ) : ZMod p)
          = ((P / (i * (p - i)) : ℕ) : ZMod p) * (-((i : ZMod p) ^ 2) * (-((i : ZMod p) ^ 2))⁻¹) := by
              rw [mul_inv_cancel₀ hsqne, mul_one]
        _ = (((P / (i * (p - i)) : ℕ) : ZMod p) * -((i : ZMod p) ^ 2)) * (-((i : ZMod p) ^ 2))⁻¹ := by ring
        _ = (P : ZMod p) * -((i : ZMod p) ^ 2)⁻¹ := by rw [hmul, inv_neg]
    -- Show ∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹ = 0
    have hsum_zero : ∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹ = 0 := by
      have hpair : ∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹ =
          ∑ i ∈ Icc (h + 1) (p - 1), ((i : ZMod p) ^ 2)⁻¹ := by
        refine Finset.sum_bij (fun i _ => p - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_Icc] at hi1 hi2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨p - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi' := Finset.mem_Icc.mp hi
          have hsub : ((p - i : ℕ) : ZMod p) = -(i : ZMod p) := by
            have h1 : ((p - i : ℕ) : ZMod p) + (i : ZMod p) = (p : ZMod p) := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
            rw [ZMod.natCast_self] at h1
            exact eq_neg_of_add_eq_zero_left h1
          rw [hsub, neg_sq]
      have hfull : (∑ i ∈ Icc 1 h, ((i : ZMod p) ^ 2)⁻¹) +
          (∑ i ∈ Icc (h + 1) (p - 1), ((i : ZMod p) ^ 2)⁻¹) =
          ∑ x : ZMod p, (x ^ 2)⁻¹ := by
        rw [← Finset.sum_union (by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega)]
        have hun : Icc 1 h ∪ Icc (h + 1) (p - 1) = Ico 1 p := by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hun]
        have h0 : ∑ x : ZMod p, (x ^ 2)⁻¹ = ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x ^ 2)⁻¹ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
          rw [zero_pow (by decide : 2 ≠ 0), inv_zero, zero_add]
        rw [h0]
        refine Finset.sum_bij (fun i _ => (i : ZMod p)) ?_ ?_ ?_ ?_
        · intro i hi
          have hi' := Finset.mem_Ico.mp hi
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hzero
          exact Nat.not_dvd_of_pos_of_lt hi'.1 hi'.2 ((ZMod.natCast_eq_zero_iff i p).mp hzero)
        · intro i1 hi1 i2 hi2 heq
          have h1 := Finset.mem_Ico.mp hi1
          have h2 := Finset.mem_Ico.mp hi2
          have hv := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt h1.2, ZMod.val_natCast_of_lt h2.2] at hv
        · intro x hx
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
          have hlt : x.val < p := ZMod.val_lt x
          have hpos : 1 ≤ x.val := by
            rcases Nat.eq_zero_or_pos x.val with h0' | hp'
            · exact absurd ((ZMod.val_eq_zero x).mp h0') hx0
            · exact hp'
          exact ⟨x.val, Finset.mem_Ico.mpr ⟨hpos, hlt⟩, ZMod.natCast_zmod_val x⟩
        · intro _ _; rfl
      have hall0 : ∑ x : ZMod p, (x ^ 2)⁻¹ = 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
          have := Nat.le_of_dvd (by decide) this; omega
        have h3ne : (3 : ZMod p) ≠ 0 := by
          intro h0; have := (ZMod.natCast_eq_zero_iff 3 p).mp h0
          have := Nat.le_of_dvd (by decide) this; omega
        set T : ZMod p := ∑ x : ZMod p, (x ^ 2)⁻¹
        have hmul : (2 : ZMod p) ^ 2 * T = T := by
          rw [Finset.mul_sum]
          have h1 : ∀ x : ZMod p, (2 : ZMod p) ^ 2 * (x ^ 2)⁻¹ = (((2 : ZMod p)⁻¹ * x) ^ 2)⁻¹ := by
            intro x; rw [mul_pow, mul_inv, inv_pow, inv_inv]
          rw [Finset.sum_congr rfl (fun x _ => h1 x)]
          exact Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p)⁻¹ (inv_ne_zero h2ne)) _ _ (fun _ => rfl)
        have h3T : (3 : ZMod p) * T = 0 := by
          have : (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by norm_num
          rw [this, sub_mul, one_mul, hmul, sub_self]
        exact (mul_eq_zero.mp h3T).resolve_left h3ne
      rw [hall0, ← hpair, ← two_mul] at hfull
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0; have := (ZMod.natCast_eq_zero_iff 2 p).mp h0
        have := Nat.le_of_dvd (by decide) this; omega
      exact (mul_eq_zero.mp hfull).resolve_left h2ne
    rw [hNz, Finset.sum_neg_distrib, hsum_zero, neg_zero, mul_zero]
  obtain ⟨q, hq⟩ := hp_dvd_N
  refine ⟨q, P, hP_pos, hP_cop, ?_⟩
  rw [hsum_eq, hq]; push_cast; ring

/-- Block product `F p m = ∏_{i=1}^{p-1} (m * p + i)`. -/
def Fblock (p m : ℕ) : ℕ := ∏ i ∈ Ico 1 p, (m * p + i)

lemma Fblock_coprime {p : ℕ} (hp : p.Prime) (m : ℕ) : Nat.Coprime p (Fblock p m) := by
  refine nat_coprime_prod_right (fun i hi => ?_)
  have hi' := Finset.mem_Ico.mp hi
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have hd_i : p ∣ i := (Nat.dvd_add_right (dvd_mul_left p m)).mp hd
  exact Nat.not_dvd_of_pos_of_lt hi'.1 hi'.2 hd_i

lemma Fblock_pair {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m : ℕ) :
    (Fblock p m : ℚ) = ∏ i ∈ Icc 1 ((p - 1) / 2),
      (((i * (p - i) : ℕ) : ℚ) + ((m * (m + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2) := by
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  unfold Fblock
  have hsplit : Ico 1 p = Icc 1 h ∪ Icc (h + 1) (p - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Icc 1 h) (Icc (h + 1) (p - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [hsplit, Finset.prod_union hdisj, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
  have hbij : ∏ i ∈ Icc (h + 1) (p - 1), ((m * p + i : ℕ) : ℚ) =
      ∏ i ∈ Icc 1 h, ((m * p + (p - i) : ℕ) : ℚ) := by
    refine Finset.prod_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi
      exact ⟨p - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Icc] at hj; congr 1; omega
  rw [hbij, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_Icc.mp hi
  have hsub : ((p - i : ℕ) : ℚ) = (p : ℚ) - (i : ℚ) := Nat.cast_sub (by omega)
  push_cast
  rw [hsub]
  ring

lemma factorial_mul_eq {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (m * p).factorial = p ^ m * m.factorial * ∏ j ∈ range m, Fblock p j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ((m + 1) * p).factorial = (m * p).factorial * ∏ i ∈ Icc 1 p, (m * p + i) := by
      have hgen : ∀ a k : ℕ, (a + k).factorial = a.factorial * ∏ i ∈ Icc 1 k, (a + i) := by
        intro a k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.factorial_succ, ihk]
          have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
          ring
      simpa [Nat.add_mul] using hgen (m * p) p
    have hIcc : ∏ i ∈ Icc 1 p, (m * p + i) = ((m + 1) * p) * Fblock p m := by
      have hs : Icc 1 p = insert p (Ico 1 p) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hs, Finset.prod_insert (by simp), Fblock]
      have : m * p + p = (m + 1) * p := by ring
      rw [this]
    rw [hsplit, hIcc, ih, Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

lemma choose_mul_Fblock {p : ℕ} (hp : 0 < p) (B D : ℕ) :
    ((B + D) * p).choose (B * p) * (∏ j ∈ range B, Fblock p j) =
      (B + D).choose B * (∏ j ∈ range B, Fblock p (D + j)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show B * p ≤ (B + D) * p by nlinarith)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show B ≤ B + D by omega)
  have hs1 : (B + D) * p - B * p = D * p := by
    rw [Nat.add_mul, Nat.add_sub_cancel_left]
  have hs2 : B + D - B = D := Nat.add_sub_cancel_left B D
  rw [hs1] at h1; rw [hs2] at h2
  have hprod_split : ∏ j ∈ range (B + D), Fblock p j =
      (∏ j ∈ range D, Fblock p j) * (∏ j ∈ range B, Fblock p (D + j)) := by
    have hs : range (B + D) = range D ∪ Ico D (B + D) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (range D) (Ico D (B + D)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hs, Finset.prod_union hd]
    congr 1
    refine Finset.prod_bij (fun j _ => j - D) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨D + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
  have hpos : 0 < p ^ (B + D) * B.factorial * D.factorial * (∏ j ∈ range D, Fblock p j) := by
    have hFp : 0 < ∏ j ∈ range D, Fblock p j :=
      Finset.prod_pos (fun j _ => Finset.prod_pos (fun i hi => by
        have := (Finset.mem_Ico.mp hi).1; omega))
    positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  have hlhs : p ^ (B + D) * B.factorial * D.factorial * (∏ j ∈ range D, Fblock p j) *
      (((B + D) * p).choose (B * p) * ∏ j ∈ range B, Fblock p j) =
      ((B + D) * p).choose (B * p) * (B * p).factorial * (D * p).factorial := by
    rw [factorial_mul_eq hp B, factorial_mul_eq hp D, pow_add]; ring
  have hrhs : p ^ (B + D) * B.factorial * D.factorial * (∏ j ∈ range D, Fblock p j) *
      ((B + D).choose B * ∏ j ∈ range B, Fblock p (D + j)) =
      ((B + D) * p).factorial := by
    rw [factorial_mul_eq hp (B + D), hprod_split, ← h2]; ring
  rw [hlhs, hrhs, h1]

/-- Main Kazandzidis F-product congruence:
`p^(3 + v_p(B) + v_p(D) + v_p(B+D)) ∣ ∏_{j<B} F(D+j) - ∏_{j<B} F(j)`. -/
lemma Fblock_prod_congr {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (B D : ℕ) (hB : 0 < B) (hD : 0 < D) :
    ((p : ℤ) ^ (3 + padicValNat p B + padicValNat p D + padicValNat p (B + D))) ∣
      ((∏ j ∈ range B, Fblock p (D + j) : ℕ) : ℤ) - ((∏ j ∈ range B, Fblock p j : ℕ) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set M := 3 + padicValNat p B + padicValNat p D + padicValNat p (B + D)
  set h := (p - 1) / 2
  have h2h : 2 * h + 1 = p := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  set P0 : ℕ := ∏ j ∈ range B, Fblock p j
  set P1 : ℕ := ∏ j ∈ range B, Fblock p (D + j)
  set F0 : ℕ := Fblock p 0
  have hF0_pos : 0 < F0 := Finset.prod_pos (fun i hi => by have := (Finset.mem_Ico.mp hi).1; omega)
  have hF0_cop : Nat.Coprime p F0 := Fblock_coprime hp 0
  have hP0_pos : 0 < P0 := Finset.prod_pos (fun j _ =>
    Finset.prod_pos (fun i hi => by have := (Finset.mem_Ico.mp hi).1; omega))
  have hP0_cop : Nat.Coprime p P0 := nat_coprime_prod_right (fun j _ => Fblock_coprime hp j)
  -- Express P1 / F0^B and P0 / F0^B as products of (1 + u_{j,i}) where p^2 ∣ u_{j,i}!
  have hF0_pair : (F0 : ℚ) = ∏ i ∈ Icc 1 h, ((i * (p - i) : ℕ) : ℚ) := by
    simpa [F0, h] using Fblock_pair hp hp5 0
  have hratio : ∀ m : ℕ, (Fblock p m : ℚ) / (F0 : ℚ) =
      ∏ i ∈ Icc 1 h, (1 + ((m * (m + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2 / ((i * (p - i) : ℕ) : ℚ)) := by
    intro m
    rw [Fblock_pair hp hp5 m, hF0_pair, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_Icc.mp hi
    have hne : ((i * (p - i) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < i * (p - i) := Nat.mul_pos (by omega) (by omega)
      positivity
    field_simp
  let u : ℕ → ℕ × ℕ → ℚ := fun shift ji =>
    (((shift + ji.1) * (shift + ji.1 + 1) : ℕ) : ℚ) * (p : ℚ) ^ 2 / ((ji.2 * (p - ji.2) : ℕ) : ℚ)
  let S_idx : Finset (ℕ × ℕ) := range B ×ˢ Icc 1 h
  have hu_p2 : ∀ shift, ∀ ji ∈ S_idx, pDvdRat p 2 (u shift ji) := by
    intro shift ji hji
    have hi' := Finset.mem_Icc.mp (Finset.mem_product.mp hji).2
    have hpos : 0 < ji.2 * (p - ji.2) := Nat.mul_pos (by omega) (by omega)
    have hcop : Nat.Coprime p (ji.2 * (p - ji.2)) :=
      ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul_right
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    exact ⟨((shift + ji.1) * (shift + ji.1 + 1) : ℕ), ji.2 * (p - ji.2), hpos, hcop, by
      simp only [u]; push_cast; ring⟩
  have hP1_eq : (P1 : ℚ) / ((F0 : ℚ) ^ B) = ∏ ji ∈ S_idx, (1 + u D ji) := by
    simp only [P1, S_idx, Finset.prod_product, Nat.cast_prod]
    rw [show (F0 : ℚ) ^ B = ∏ _j ∈ range B, (F0 : ℚ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => hratio (D + j))
  have hP0_eq : (P0 : ℚ) / ((F0 : ℚ) ^ B) = ∏ ji ∈ S_idx, (1 + u 0 ji) := by
    simp only [P0, S_idx, Finset.prod_product, Nat.cast_prod]
    rw [show (F0 : ℚ) ^ B = ∏ _j ∈ range B, (F0 : ℚ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => by simpa [u] using hratio j)
  -- Apply truncLog_prod to both products!
  obtain ⟨hQ1_2, hQ1_log⟩ := truncLog_prod S_idx (M := M) hp hp5 (u D) (hu_p2 D)
  obtain ⟨hQ0_2, hQ0_log⟩ := truncLog_prod S_idx (M := M) hp hp5 (u 0) (hu_p2 0)
  -- Show ∑ truncLog M (u D ji) - ∑ truncLog M (u 0 ji) has pDvdRat p M!
  have hlog_diff : pDvdRat p M (∑ ji ∈ S_idx, truncLog M (u D ji) - ∑ ji ∈ S_idx, truncLog M (u 0 ji)) := by
    have hrew : (∑ ji ∈ S_idx, truncLog M (u D ji)) - (∑ ji ∈ S_idx, truncLog M (u 0 ji)) =
        ∑ k ∈ Icc 1 M, ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) / (k : ℚ)) *
          (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
          (∑ j ∈ range B, (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                            ((j : ℤ) * ((j : ℤ) + 1)) ^ k : ℤ) : ℚ)) := by
      simp only [truncLog, ← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      conv_lhs => simp only [S_idx, Finset.sum_product, u, mul_pow, div_pow, ← pow_mul]
      have hcomm : ∑ j ∈ range B, ∑ i ∈ Icc 1 h,
          ((-1 : ℚ) ^ (k - 1) * ((((D + j) * (D + j + 1) : ℕ) : ℚ) ^ k * (p : ℚ) ^ (2 * k) /
            ((i * (p - i) : ℕ) : ℚ) ^ k) / (k : ℚ) -
           (-1 : ℚ) ^ (k - 1) * ((((0 + j) * (0 + j + 1) : ℕ) : ℚ) ^ k * (p : ℚ) ^ (2 * k) /
            ((i * (p - i) : ℕ) : ℚ) ^ k) / (k : ℚ)) =
          ∑ j ∈ range B, ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) / (k : ℚ)) *
            (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
            (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
              ((j : ℤ) * ((j : ℤ) + 1)) ^ k : ℤ) : ℚ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        push_cast
        rw [inv_pow]
        ring
      rw [hcomm, ← Finset.mul_sum]
    rw [hrew]
    refine pDvdRat_sum (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hV : (p : ℤ) ^ (padicValNat p B + padicValNat p D + padicValNat p (B + D)) ∣
        ((B * D * (B + D) : ℕ) : ℤ) := by
      have h1 : p ^ padicValNat p B ∣ B := pow_padicValNat_dvd
      have h2 : p ^ padicValNat p D ∣ D := pow_padicValNat_dvd
      have h3 : p ^ padicValNat p (B + D) ∣ B + D := pow_padicValNat_dvd
      have hmul : p ^ (padicValNat p B + padicValNat p D + padicValNat p (B + D)) ∣ B * D * (B + D) := by
        rw [pow_add, pow_add]; exact mul_dvd_mul (mul_dvd_mul h1 h2) h3
      exact_mod_cast hmul
    have hSk_dvd : (p : ℤ) ^ (padicValNat p B + padicValNat p D + padicValNat p (B + D)) ∣
        ((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                          ((j : ℤ) * ((j : ℤ) + 1)) ^ k) :=
      hV.trans (power_sum_dvd k B D)
    set V := padicValNat p B + padicValNat p D + padicValNat p (B + D)
    have hinv_sum_0 : pDvdRat p 0 (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) := by
      refine pDvdRat_sum (fun i hi => ?_)
      have hi' := Finset.mem_Icc.mp hi
      have hpos : 0 < i * (p - i) := Nat.mul_pos (by omega) (by omega)
      have hcop : Nat.Coprime p (i * (p - i)) :=
        ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).mul_right
          ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      simpa using pDvdRat_pow (pDvdRat_inv_nat hpos hcop) k
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hinv1 := half_sum_inv_p_dvd hp hp5
      have hS1_eq : ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ 1 -
          ((j : ℤ) * ((j : ℤ) + 1)) ^ 1) = ((B * D * (B + D) : ℕ) : ℤ) := by
        have h1 : ∀ B' : ℕ, ∑ j ∈ range B', ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ 1 -
            ((j : ℤ) * ((j : ℤ) + 1)) ^ 1) = ((B' * D * (B' + D) : ℕ) : ℤ) := by
          intro B'
          induction B' with
          | zero => simp
          | succ B' ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        exact h1 B
      have hS1_p : pDvdRat p V (∑ j ∈ range B, (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ 1 -
          ((j : ℤ) * ((j : ℤ) + 1)) ^ 1 : ℤ) : ℚ)) := by
        rw [← Int.cast_sum, hS1_eq]
        exact pDvdRat_of_int _ hV
      have hp2 : pDvdRat p 2 ((-1 : ℚ) ^ (1 - 1) * (p : ℚ) ^ (2 * 1) / ((1 : ℕ) : ℚ)) := by
        refine ⟨1, 1, Nat.one_pos, Nat.coprime_one_right p, ?_⟩; norm_num
      have hinv1' : pDvdRat p 1 (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ 1) := by
        simpa only [pow_one] using hinv1
      have hprod := pDvdRat_mul (pDvdRat_mul hp2 hinv1') hS1_p
      exact pDvdRat_mono (by omega : M ≤ 2 + 1 + V) hprod
    · have hk2 : 2 ≤ k := by omega
      have hSk_q : pDvdRat p V ((((2 * k + 1).factorial : ℤ) *
          ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                          ((j : ℤ) * ((j : ℤ) + 1)) ^ k) : ℤ) : ℚ) :=
        pDvdRat_of_int _ hSk_dvd
      have hp2k : pDvdRat p (2 * k) ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k)) := by
        refine ⟨(-1 : ℤ) ^ (k - 1), 1, Nat.one_pos, Nat.coprime_one_right p, ?_⟩
        push_cast; ring
      have hnum := pDvdRat_mul (pDvdRat_mul hp2k hinv_sum_0) hSk_q
      have hvp_k : 4 * padicValNat p k ≤ k - 1 := four_mul_padicValNat_le hp hp5 hk1
      have hvp_fac : 4 * padicValNat p (2 * k + 1).factorial ≤ 2 * k + 1 :=
        four_mul_padicValNat_factorial_le hp hp5
      have hvp_prod : padicValNat p (k * (2 * k + 1).factorial) =
          padicValNat p k + padicValNat p (2 * k + 1).factorial :=
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
      have hbound : 3 + padicValNat p (k * (2 * k + 1).factorial) ≤ 2 * k := by omega
      have hdiv := pDvdRat_div_nat hp (Nat.mul_pos (by omega) (Nat.factorial_pos _))
        le_rfl (by omega : padicValNat p (k * (2 * k + 1).factorial) ≤ 2 * k + 0 + V) hnum
      have hrew_k : ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) / (k : ℚ)) *
          (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
          (∑ j ∈ range B, (((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                            ((j : ℤ) * ((j : ℤ) + 1)) ^ k : ℤ) : ℚ)) =
          ((-1 : ℚ) ^ (k - 1) * (p : ℚ) ^ (2 * k) *
            (∑ i ∈ Icc 1 h, (((i * (p - i) : ℕ) : ℚ)⁻¹) ^ k) *
            ((((2 * k + 1).factorial : ℤ) *
              ∑ j ∈ range B, ((((D : ℤ) + (j : ℤ)) * ((D : ℤ) + (j : ℤ) + 1)) ^ k -
                              ((j : ℤ) * ((j : ℤ) + 1)) ^ k) : ℤ) : ℚ)) /
            ((k * (2 * k + 1).factorial : ℕ) : ℚ) := by
        rw [← Int.cast_sum]
        have hfacne : ((2 * k + 1).factorial : ℚ) ≠ 0 := by positivity
        have hkne : (k : ℚ) ≠ 0 := by positivity
        push_cast
        field_simp
      rw [hrew_k]
      exact pDvdRat_mono (by omega : M ≤ 2 * k + 0 + V - padicValNat p (k * (2 * k + 1).factorial)) hdiv
  -- Combine: truncLog M (P1/F0^B - 1) - truncLog M (P0/F0^B - 1) has pDvdRat p M!
  set q1 : ℚ := (P1 : ℚ) / ((F0 : ℚ) ^ B) - 1
  set q0 : ℚ := (P0 : ℚ) / ((F0 : ℚ) ^ B) - 1
  rw [← hP1_eq] at hQ1_2 hQ1_log
  rw [← hP0_eq] at hQ0_2 hQ0_log
  have hlog_q : pDvdRat p M (truncLog M q1 - truncLog M q0) := by
    have h1 := pDvdRat_add (pDvdRat_sub hQ1_log hQ0_log) hlog_diff
    convert h1 using 1
    ring
  -- Define w = (P1 - P0) / P0 so 1 + q1 = (1 + q0) * (1 + w)
  set w : ℚ := ((P1 : ℚ) - (P0 : ℚ)) / (P0 : ℚ)
  have h1q1 : 1 + q1 = (1 + q0) * (1 + w) := by
    have hP0ne : (P0 : ℚ) ≠ 0 := by positivity
    have hF0ne : (F0 : ℚ) ^ B ≠ 0 := pow_ne_zero B (by positivity)
    simp only [q1, q0, w]; field_simp; ring
  have hq1_eq : q1 = q0 + w + q0 * w := by linarith
  have hw2 : pDvdRat p 2 w := by
    have hq10 : pDvdRat p 2 (q1 - q0) := pDvdRat_sub hQ1_2 hQ0_2
    have hF0B : pDvdRat p 0 (((F0 : ℚ) ^ B) / (P0 : ℚ)) := by
      refine ⟨(F0 : ℤ) ^ B, P0, hP0_pos, hP0_cop, ?_⟩; push_cast; ring
    have hw_eq : w = (q1 - q0) * (((F0 : ℚ) ^ B) / (P0 : ℚ)) := by
      have hP0ne : (P0 : ℚ) ≠ 0 := by positivity
      have hF0ne : (F0 : ℚ) ^ B ≠ 0 := pow_ne_zero B (by positivity)
      simp only [q1, q0, w]; field_simp; ring
    rw [hw_eq]
    simpa using pDvdRat_mul hq10 hF0B
  have hmul_log := truncLog_mul (M := M) hp hp5 hQ0_2 hw2
  rw [← hq1_eq] at hmul_log
  have hlog_w : pDvdRat p M (truncLog M w) := by
    have h := pDvdRat_sub hlog_q hmul_log
    convert h using 1
    ring
  have hwM : pDvdRat p M w := truncLog_inj hp hp5 hw2 hlog_w
  -- Multiply by P0 to get pDvdRat p M ((P1 - P0 : ℤ) : ℚ)!
  have hdiff_q : pDvdRat p M ((((P1 : ℤ) - (P0 : ℤ) : ℤ) : ℚ)) := by
    have hP0_0 : pDvdRat p 0 (P0 : ℚ) := pDvdRat_of_int_zero p (P0 : ℤ)
    have hmul := pDvdRat_mul hwM hP0_0
    have hP0ne : (P0 : ℚ) ≠ 0 := by positivity
    have heq : w * (P0 : ℚ) = (((P1 : ℤ) - (P0 : ℤ) : ℤ) : ℚ) := by
      simp only [w]; push_cast; field_simp
    rw [heq] at hmul
    simpa using hmul
  exact int_dvd_of_pDvdRat hdiff_q

/-- Kazandzidis congruence with extra `p`-adic factor from `C(B+D, B)`:
`p^(3 + v_p(B) + v_p(D) + v_p(B+D) + v_p(C(B+D, B))) ∣ C((B+D)p, Bp) - C(B+D, B)` (in `ℤ`). -/
lemma kazandzidis_pow {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (B D : ℕ) (hB : 0 < B) (hD : 0 < D) :
    ((p : ℤ) ^ (3 + padicValNat p B + padicValNat p D + padicValNat p (B + D) +
        padicValNat p ((B + D).choose B))) ∣
      (((B + D) * p).choose (B * p) : ℤ) - ((B + D).choose B : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  set E := 3 + padicValNat p B + padicValNat p D + padicValNat p (B + D)
  set V := padicValNat p ((B + D).choose B)
  set P0 : ℕ := ∏ j ∈ range B, Fblock p j
  set P1 : ℕ := ∏ j ∈ range B, Fblock p (D + j)
  have hrel : (((B + D) * p).choose (B * p) : ℤ) * (P0 : ℤ) = ((B + D).choose B : ℤ) * (P1 : ℤ) := by
    exact_mod_cast choose_mul_Fblock hp.pos B D
  have hsub : ((((B + D) * p).choose (B * p) : ℤ) - ((B + D).choose B : ℤ)) * (P0 : ℤ) =
      ((B + D).choose B : ℤ) * ((P1 : ℤ) - (P0 : ℤ)) := by linarith
  have hP0_cop : Nat.Coprime p P0 := nat_coprime_prod_right (fun j _ => Fblock_coprime hp j)
  have hd1 : (p : ℤ) ^ E ∣ (P1 : ℤ) - (P0 : ℤ) := Fblock_prod_congr hp hp5 B D hB hD
  have hd2 : (p : ℤ) ^ V ∣ ((B + D).choose B : ℤ) := by
    exact_mod_cast pow_padicValNat_dvd (p := p) (n := (B + D).choose B)
  have hmul : (p : ℤ) ^ (E + V) ∣ (P0 : ℤ) * ((((B + D) * p).choose (B * p) : ℤ) - ((B + D).choose B : ℤ)) := by
    rw [mul_comm, hsub, pow_add, mul_comm ((p : ℤ) ^ E)]
    exact mul_dvd_mul hd2 hd1
  have hcopZ : IsCoprime ((p : ℤ) ^ (E + V)) (P0 : ℤ) :=
    (Nat.isCoprime_iff_coprime.mpr hP0_cop).pow_left
  exact hcopZ.dvd_of_dvd_mul_left hmul

/-- Part 3 helper: `p^(v_p(A) - v_p(B)) ∣ C(A, B)` whenever `0 < B ≤ A` and `v_p(B) ≤ v_p(A)`. -/
lemma padicValNat_choose_ge {p A B : ℕ} (hp : p.Prime) (hB : 0 < B) (hBA : B ≤ A) :
    padicValNat p A - padicValNat p B ≤ padicValNat p (A.choose B) := by
  have : Fact p.Prime := ⟨hp⟩
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hch_pos : 0 < A.choose B := Nat.choose_pos hBA
  have hmul : B * A.choose B = A * (A - 1).choose (B - 1) := by
    have := Nat.add_one_mul_choose_eq (A - 1) (B - 1)
    rw [Nat.sub_add_cancel hA, Nat.sub_add_cancel hB] at this
    linarith
  have hv := congrArg (padicValNat p) hmul
  have hprev_pos : 0 < (A - 1).choose (B - 1) := Nat.choose_pos (by omega)
  rw [padicValNat.mul (by omega) (by omega), padicValNat.mul (by omega) (by omega)] at hv
  omega


end OeisA363986Part23
end
end
