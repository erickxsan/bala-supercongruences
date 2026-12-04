import AperyTowerHarmonic

namespace AperyTowerEndpoint
open Finset AperyLogBlocks AperyBernoulli OeisA363986Part23

private theorem defect_split (n : ℕ) :
    defect n = 2*((n:ℚ)^2*liftedT n)+5*((n:ℚ)^2*powerSum 2 (n-1)) := by
  have eqn : partialSum (n-1) = 2*liftedT n+5*powerSum 2 (n-1) := by
    simp only [partialSum,liftedT,powerSum,invAt,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  rw [defect,eqn]
  ring

/-- The harmonic endpoint and the known first diagonal digit eliminate
the harmonic term at every height. Only scale independence of the
Wronskian term of R15 remains in this criterion. -/
theorem defect_iff_wronskian_digit {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (a : ℕ) :
    let m := p^(a+1)
    let t := p^a
    pDvdRat p (3*(a+1)+1) (defect m-defect t) ↔
      pDvdRat p (3*(a+1)+1) ((m:ℚ)^2*liftedT m-(t:ℚ)^2*liftedT t-
        (t:ℚ)^3*(p:ℚ)^2*liftedT p) := by
  intro m t
  let d := (m:ℚ)^2*liftedT m-(t:ℚ)^2*liftedT t-(t:ℚ)^3*(p:ℚ)^2*liftedT p
  have base := pDvdRat_mul (pDvdRat_pow (prime_power (p:=p) a) 3) (first_normalized_digit hp)
  rw [show 3*a+4=3*(a+1)+1 by omega,defect_split p,show defect 1=0 by simp [defect,partialSum],sub_zero] at base
  have harm := pDvdRat_mul (pDvdRat_of_int_zero p 5) (AperyTowerHarmonic.harmonic_endpoint_digit hp a)
  rw [zero_add] at harm
  have rem : pDvdRat p (3*(a+1)+1) (defect m-defect t-2*d) := by
    convert pDvdRat_add base harm using 1
    rw [defect_split,defect_split]
    dsimp only [d,m,t]
    push_cast
    ring
  constructor
  · intro h
    have half := pDvdRat_inv_nat (p:=p) (by decide : 0<2) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
    have z := pDvdRat_mul half (pDvdRat_sub h rem)
    rw [zero_add,sub_sub_cancel] at z
    change pDvdRat p _ d
    convert z using 1
    push_cast
    ring
  · intro h
    change pDvdRat p _ d at h
    convert pDvdRat_add rem (pDvdRat_add h h) using 1
    ring

#print axioms defect_iff_wronskian_digit
end AperyTowerEndpoint
