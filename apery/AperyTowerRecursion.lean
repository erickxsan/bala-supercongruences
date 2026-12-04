import AperyTowerDeterminant

namespace AperyTowerMatrix
open Matrix
variable {K : Type*} [Field K] [CharZero K]

private def raw (x : K) (r : ℕ) := ((factors x r)^2)⁻¹ • block x r

omit [CharZero K] in
private theorem factors_append (x : K) (k l : ℕ) :
    factors x (k+l) = factors (x+k) l * factors x k := by
  induction l with
  | zero => simp [factors]
  | succ l ih =>
    change (x+↑(k+l)+1)*factors x (k+l) = ((x+k+l+1)*factors (x+k) l)*factors x k
    rw [ih,Nat.cast_add]
    ring

omit [CharZero K] in
private theorem raw_append (x : K) (k l : ℕ) :
    raw x (k+l) = raw (x+k) l * raw x k := by
  simp [raw,block_append,factors_append,mul_pow,
    smul_smul,mul_comm]

private theorem normalized_raw (x : K) (q : ℕ) (hq : 0<q) (hx : x+1≠0) :
    normalized x (q-1) = (x+1)^2 • raw ((q:K)*x) q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  dsimp only [normalized,raw]
  simp only [Nat.succ_sub_one,Nat.cast_succ,smul_smul]
  rw [factors,show (k+1:K)*x+k+1=(k+1)*(x+1) by ring]
  congr 1
  simp only [mul_pow,mul_inv_rev]
  have nz := pow_ne_zero 2 hx
  field_simp

/-- Product of the normalized transfers of length q, in recurrence order. -/
def childTransfers (q : ℕ) (x : K) : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => 1
  | m+1 => normalized (x+m) (q-1) * childTransfers q x m

private theorem child_raw (x : K) (q m : ℕ) (hq : 0<q)
    (hx : ∀ j < m, x+j+1 ≠ 0) :
    childTransfers q x m = (factors x m)^2 • raw ((q:K)*x) (q*m) := by
  induction m with
  | zero => simp [childTransfers,raw,block,factors]
  | succ m ih =>
    rw [childTransfers,ih (fun j hj => hx _ (by omega)),normalized_raw _ _ hq (hx _ (by omega)),
      Nat.mul_succ,raw_append,factors]
    rw [show (q:K)*(x+m) = q*x+↑(q*m) by push_cast; ring]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_pow]
    rw [mul_comm ((factors x m)^2)]

/-- Cleared product recursion for successive normalized scales.
It holds in characteristic zero at all regular child arguments, so it
also applies with an indeterminate in the field of rational functions. -/
theorem normalized_children (p q : ℕ) (hp : 0<p) (hq : 0<q) (t : K)
    (reg : ∀ j<p, (p:K)*t+j+1 ≠ 0) :
    ((p:K)^2 * (factors ((p:K)*t) (p-1))^2) • normalized t (p*q-1) =
      childTransfers q ((p:K)*t) p := by
  have last : (p:K)*t+(↑(p-1):K)+1=(p:K)*(t+1) := by
    rw [Nat.cast_sub hp,Nat.cast_one]
    ring
  have nz : t+1 ≠ 0 := fun h => reg (p-1) (by omega) (by rw [last,h,mul_zero])
  rw [child_raw _ _ _ hq reg,normalized_raw _ _ (Nat.mul_pos hp hq) nz,smul_smul]
  conv_rhs => arg 1; rw [←Nat.sub_add_cancel hp,factors,Nat.sub_add_cancel hp]
  rw [last,Nat.mul_comm q p]
  push_cast
  rw [show (q:K)*(p*t)=(p*q)*t by ring]
  congr 1
  ring

#print axioms normalized_children
end AperyTowerMatrix
