import AperyScaleSeven

namespace AperyTowerMatrix

open Matrix AperyScaleSeven
variable {R : Type*} [CommRing R]

/-- Ordered product of the numerator matrices on a consecutive block. -/
def block (t : R) : ℕ → Matrix (Fin 2) (Fin 2) R
  | 0 => 1
  | k+1 => step (t+k) * block t k

theorem step_transpose (t : R) : (step t).transpose = step (-1-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [step, Matrix.transpose_apply] <;> ring

theorem block_head (t : R) (k : ℕ) : block t (k+1) = block (t+1) k * step t := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    change step _ * block t (k+1) = (step _ * block (t+1) k) * step t
    rw [ih, Matrix.mul_assoc, Nat.cast_succ]
    rw [show t+(k+1)=t+1+k by ring]

theorem block_transpose (t : R) (k : ℕ) :
    (block t k).transpose = block (-t-k) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block, Matrix.transpose_mul, ih, step_transpose, block_head, Nat.cast_succ]
    rw [show -t-(k+1)+1 = -t-k by ring, show -1-(t+k) = -t-(k+1) by ring]

/-- Reflection of the numerator block at each prime-power scale. -/
theorem scale_reciprocity (t : R) (p e : ℕ) :
    (block ((p:R)^e*t) (p^e)).transpose = block ((p:R)^e*(-1-t)) (p^e) := by
  rw [block_transpose, Nat.cast_pow]
  congr 1
  ring

/-- Product of the interior denominator factors (before squaring). -/
def factors (t : R) : ℕ → R
  | 0 => 1
  | k+1 => (t+k+1)*factors t k

private theorem factors_head (t : R) (k : ℕ) :
    factors t (k+1) = (t+1)*factors (t+1) k := by
  induction k with
  | zero => simp [factors]
  | succ k ih =>
    change (t+↑(k+1)+1)*factors t (k+1) = (t+1)*((t+1+k+1)*factors (t+1) k)
    rw [ih, Nat.cast_succ]
    ring

theorem factors_reflect (t : R) (k : ℕ) :
    factors (-t-(k+1)) k = (-1:R)^k*factors t k := by
  induction k with
  | zero => simp [factors]
  | succ k ih =>
    rw [factors_head, Nat.cast_succ, show -t-(k+1+1)+1 = -t-(k+1) by ring,
      ih, pow_succ, factors]
    ring

/-- The rational-function model for the normalized transfer of length k+1.
The last denominator cancels against the endpoint normalization. -/
def normalized {K : Type*} [Field K] (t : K) (k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  let q := (k+1:K)
  ((q * factors (q*t) k)^2)⁻¹ • block (q*t) (k+1)

theorem normalized_transpose {K : Type*} [Field K] (t : K) (k : ℕ) :
    (normalized t k).transpose = normalized (-1-t) k := by
  dsimp only [normalized]
  rw [Matrix.transpose_smul, block_transpose, Nat.cast_succ,
    show (k+1:K)*(-1-t) = -((k+1)*t)-(k+1) by ring, factors_reflect]
  congr 2
  have h : ((-1:K)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  simp [mul_pow,h]

#print axioms normalized_transpose
#print axioms scale_reciprocity
end AperyTowerMatrix
