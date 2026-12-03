import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AperyWronskian
variable {K : Type*} [Field K]

private def wr (B Z : ℕ → K) (i : ℕ) :=
  (-1 : K)^i * (i+1 : K)^2 * (B i * Z (i+1) - B (i+1) * Z i)

private def upper (B : ℕ → K) (η : K) (i : ℕ) :=
  (-1 : K)^(i+1) * (η * B (i+1)^2 - 5 * B (i+1)*B i) / (i+1 : K)^2

private def lower (B : ℕ → K) (α η : K) (i : ℕ) :=
  (-1 : K)^i * (α * B i * B (i+1) + η * B i^2) / (i+1 : K)^2

def fullTerm (B : ℕ → K) (i : ℕ) :=
  (-1 : K)^(i+1) * (2 * B (i+1)^2 + 3 * B (i+1)*B i - 2 * B i^2) / (i+1 : K)^2

/-- The coefficient of the undeformed recurrence at the middle shift
    can be arbitrary, since it cancels in the Wronskian. -/
theorem exact_boundary (B Z : ℕ → K) (T : ℕ → K) (m : ℕ) (v : K)
    (hB : ∀ i < m, (i+2 : K)^2 * B (i+2) =
      T i * B (i+1) + (i+1 : K)^2 * B i)
    (hZ : ∀ i < m, (i+2 : K)^2 * Z (i+2) =
      T i * Z (i+1) + (i+1 : K)^2 * Z i -
      ((10-15*v)*B (i+2) / (i+2 : K)^2 +
       (10*v-10)*((i+1 : K)⁻¹^2+(i+2 : K)⁻¹^2)*B (i+1) -
       5*B i/(i+1 : K)^2))
    (b0 : B 0 = 1) (b1 : B 1 = 3) (z0 : Z 0 = 0) (z1 : Z 1 = 35*v-20)
    : (5*v-5) * ∑ i ∈ Finset.range (m+1), fullTerm B i =
      -((-1 : K)^m*(m+1 : K)^2*(B m*Z (m+1)-B (m+1)*Z m))+
      (-1 : K)^(m+1)*((10*v-10)*B (m+1)^2-5*B (m+1)*B m)/(m+1 : K)^2 := by
  let U := upper B (10*v-10)
  let V := lower B (10-15*v) (10*v-10)
  have step (i : ℕ) (hi : i < m) : wr B Z i - wr B Z (i+1) = U i + V (i+1) := by
    dsimp [wr,U,V,upper,lower]
    push_cast
    rw [pow_succ (-1 : K) i]
    simp only [div_eq_mul_inv, inv_pow] at *
    have h₁ := hB i hi
    have h₂ := hZ i hi
    linear_combination (norm := ring_nf) (-1:K)^i * B (i+1) * h₂ -
      (-1:K)^i * Z (i+1) * h₁
  have part (j : ℕ) (hj : j ≤ m) :
      ∑ i ∈ Finset.range (j+1), (U i+V i) =
        wr B Z 0 - wr B Z j + V 0 + U j := by
    induction j with
    | zero => simp [add_comm]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      linear_combination -(step j (by omega))
  have middle (i : ℕ) : (5*v-5)*fullTerm B i = U i + V i := by
    simp only [U,V,fullTerm,upper,lower,pow_succ (-1:K),div_eq_mul_inv]
    ring
  rw [Finset.mul_sum]
  simp_rw [middle]
  rw [part m le_rfl]
  simp [wr,U,V,lower,upper,b0,b1,z0,z1]
  <;> ring

theorem cancellation (B Z : ℕ → K) (T : ℕ → K) (m : ℕ) (v : K)
    (hB : ∀ i < m, (i+2 : K)^2 * B (i+2) =
      T i * B (i+1) + (i+1 : K)^2 * B i)
    (hZ : ∀ i < m, (i+2 : K)^2 * Z (i+2) =
      T i * Z (i+1) + (i+1 : K)^2 * Z i -
      ((10-15*v)*B (i+2) / (i+2 : K)^2 +
       (10*v-10)*((i+1 : K)⁻¹^2+(i+2 : K)⁻¹^2)*B (i+1) -
       5*B i/(i+1 : K)^2))
    (b0 : B 0 = 1) (b1 : B 1 = 3) (z0 : Z 0 = 0) (z1 : Z 1 = 35*v-20)
    (bm : B m = -3) (bl : B (m+1) = 1) (zz : 3*Z (m+1)+Z m = 10*v+5)
    (index : (m+1 : K) = -1) (sign : (-1 : K)^m = -1)
    (unit : 5*v-5 ≠ 0) : ∑ i ∈ Finset.range (m+1), fullTerm B i = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left unit
  rw [exact_boundary B Z T m v hB hZ b0 b1 z0 z1,bm,bl,index,pow_succ (-1:K) m,sign]
  linear_combination -zz

#print axioms exact_boundary
#print axioms cancellation
end AperyWronskian

