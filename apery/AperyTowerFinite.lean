import AperyTowerObstruction

namespace AperyTowerFinite
open Finset PowerSeries AperyDiagonal AperyExpTransport AperyReflection OeisA363986Part23
open scoped PowerSeries

/-- Exact Apéry recurrence, retaining the previous value at each step. -/
def adjacent : ℕ → ℕ × ℕ
  | 0 => (3,1)
  | n+1 =>
    let v := adjacent n
    (((11*(n+1)*(n+2)+3)*v.1+(n+1)^2*v.2)/(n+2)^2,v.1)

theorem adjacent_eq (n : ℕ) : adjacent n=(BN (n+1),BN n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [adjacent,ih,←bn_rec,Nat.mul_div_cancel_left _ (by positivity : 0<(n+2)^2)]

def row (s : Bool) : ℕ → ℚ
  | 0 => 1
  | n+1 =>
    let v := adjacent n
    if s then ((v.1:ℚ)+2*v.2)/5 else (2*(v.1:ℚ)-v.2)/5

theorem row_eq (s : Bool) (n : ℕ) : row s n=(input s n:ℚ) := by
  cases n with
  | zero => cases s <;> decide
  | succ n =>
    have h := AperyInputs.linear_input n s
    have bn (k : ℕ) : AperyInputs.B k=(BN k:ℚ) := by simp [AperyInputs.B,BN]
    simp only [row,adjacent_eq]
    cases s <;> simp [bn] at h ⊢ <;> linarith

def accum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => accum f n+f n

private theorem accum_eq (f : ℕ → ℚ) (n : ℕ) : accum f n=∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,sum_range_succ]

def primitiveValue (p : ℕ) (s : Bool) (j : ℕ) : ℚ := (row s (p*j)-row s j)/j/j
def unitValue (p : ℕ) (s : Bool) (j : ℕ) : ℚ := if p∣j then 0 else row s j/j

/-- A finite exact evaluation of the coefficient of the second obstruction. -/
def value (p : ℕ) (s : Bool) (M : ℕ) : ℚ :=
  let N := p*M
  primitiveValue p s M-
    accum (fun j => (if j=0 then 0 else row s j)*primitiveValue p s (M-j)) (M+1)+
    (p:ℚ)^2/2*accum (fun j => unitValue p s j*unitValue p s (N-j)) (N+1)

theorem value_eq (p : ℕ) (s : Bool) (M : ℕ) : value p s M=coeff M (obstruction2 p s) := by
  simp only [obstruction2,sub_mul,one_mul,map_add,map_sub,coeff_C_mul,cart,coeff_mk]
  rw [pow_two (unitLog p s)]
  simp only [value,accum_eq,primitiveValue,unitValue,row_eq,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,unitLog,inputSeries,primitive,coeff_mk]

def passes (p : ℕ) (s : Bool) : Prop :=
  let q := value p s (p^2)
  (p:ℤ)^5∣q.num ∧ p.Coprime q.den

instance (p : ℕ) (s : Bool) : Decidable (passes p s) := by unfold passes; infer_instance

theorem coeff_of_passes (p : ℕ) (s : Bool) (pass : passes p s) :
    pDvdRat p 5 (coeff (p^2) (obstruction2 p s)) := by
  let q := value p s (p^2)
  obtain ⟨⟨k,hk⟩,hc⟩ := pass
  rw [←value_eq]; change pDvdRat p 5 q
  refine ⟨k,q.den,q.den_pos,hc,?_⟩
  have h := Rat.num_div_den q
  change q.num=(p:ℤ)^5*k at hk
  rw [hk,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
  exact h.symm

theorem pure_of_passes {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : Bool) (pass : passes p s) :
    (p:ℤ)^9 ∣ (u s (p^3)).num-(u s (p^2)).num :=
  (AperyTowerTransport.height_three_pure_iff hp s).mpr (coeff_of_passes p s pass)

#print axioms value_eq
#print axioms pure_of_passes
end AperyTowerFinite
