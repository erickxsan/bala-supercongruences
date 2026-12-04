import AperyTowerPure

namespace AperyTowerPure
open PowerSeries AperyDiagonal AperyExpTransport AperyTowerTransport OeisA363986Part23
variable {p : ℕ} [Fact p.Prime]

private noncomputable abbrev Q (p : ℕ) [Fact p.Prime] (s : Bool) :=
  obstruction p (Fact.out : p.Prime).ne_zero s

private theorem zero_coeff (s : Bool) : coeff 0 (Q p s) = 0 := by
  simp [Q,obstruction,cart,coeff_zero_eq_constantCoeff_apply,primitive,delta,exponent]

/-- In the pure-power reduction the diagonal congruence detects the
top obstruction coefficient in both directions. -/
theorem pure_iff (hp : 7 ≤ p) (s : Bool) (a : ℕ)
    (lower : ∀ k < p^a, ∀ b ≤ a, p^b ∣ k →
      pDvdRat p (b+3) (coeff k (obstruction p (Fact.out : p.Prime).ne_zero s))) :
    ((p:ℤ)^(3*(a+1)) ∣ (u s (p^(a+1))).num-(u s (p^a)).num) ↔
      pDvdRat p (a+3) (coeff (p^a) (obstruction p (Fact.out : p.Prime).ne_zero s)) := by
  have tr := pure_coefficient hp s a lower
  dsimp only at tr
  rw [←pow_succ'] at tr
  constructor
  · intro h
    have d := pDvdRat_of_int _ h
    rw [Int.cast_sub,u_integer,u_integer] at d
    have e := pDvdRat_sub d tr
    rw [sub_sub_cancel] at e
    have v := pDvdRat_div_nat (Fact.out : p.Prime) (pow_pos (Fact.out : p.Prime).pos (2*a))
      (show padicValNat p (p^(2*a)) ≤ 2*a by simp)
      (show 2*a ≤ 3*(a+1) by omega) e
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rwa [show 3*(a+1)-2*a=a+3 by omega,Nat.cast_pow,Nat.cast_pow,←pow_mul,
      Nat.mul_comm a 2,mul_div_cancel_left₀ _ (pow_ne_zero _ nz)] at v
  · intro h
    have v := pDvdRat_mul (pDvdRat_pow (AperyBernoulli.prime_power (p:=p) a) 2) h
    rw [show 2*a+(a+3)=3*(a+1) by omega,←Nat.cast_pow] at v
    have d := pDvdRat_add tr v
    apply int_dvd_of_pDvdRat
    simpa only [Int.cast_sub,u_integer,sub_add_cancel] using d

/-- Once the complementary bilinear blocks give the scalar propagation
formula, all prime-power tests through a finite height imply the full
diagonal divisibility through that height. The index may contain extra
factors of p. -/
theorem all_of_pure_of_scalar (hp : 7 ≤ p) (s : Bool) (D : ℕ)
    (pureTest : ∀ a < D, (p:ℤ)^(3*(a+1)) ∣ (u s (p^(a+1))).num-(u s (p^a)).num)
    (scalar : ∀ a < D, (∀ b < a, ∀ h, pDvdRat p (b+3) (coeff (p^b*h) (obstruction p (Fact.out : p.Prime).ne_zero s))) →
      ∀ h, pDvdRat p (a+3) (coeff (p^a*h) (obstruction p (Fact.out : p.Prime).ne_zero s) -
          (AperyLogBlocks.convZ h : ℚ)*coeff (p^a) (obstruction p (Fact.out : p.Prime).ne_zero s))) :
    ∀ a < D, ∀ n, (p:ℤ)^(3*(a+1)) ∣ (u s (n*p^(a+1))).num-(u s (n*p^a)).num := by
  have bounds (a : ℕ) (ha : a < D) : ∀ h, pDvdRat p (a+3) (coeff (p^a*h) (Q p s)) := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      have prev := fun b (hb : b < a) => ih b hb (lt_trans hb ha)
      have top := (pure_iff hp s a (by
        intro k hk b hb dv
        by_cases z : k=0
        · subst k
          change pDvdRat p (b+3) (coeff 0 (Q p s))
          rw [zero_coeff]
          exact pDvdRat_zero .. 
        have lt : b < a := by
          by_contra!
          have eq : b=a := by omega
          exact (Nat.not_le_of_lt hk) (eq ▸ Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv)
        obtain ⟨h,rfl⟩ := dv
        exact prev b lt h)).mp (pureTest a ha)
      intro h
      have prod := pDvdRat_mul (pDvdRat_of_int_zero p (AperyLogBlocks.convZ h)) top
      rw [zero_add] at prod
      have v := pDvdRat_add (scalar a ha prev h) prod
      simpa only [sub_add_cancel,Q] using v
  intro a ha n
  apply diagonal_of_coefficients hp s a n
  rintro k _ b hb ⟨h,rfl⟩
  exact bounds b (lt_of_le_of_lt hb ha) h

#print axioms pure_iff
#print axioms all_of_pure_of_scalar
end AperyTowerPure
