import AperyTowerOrbit
import Mathlib.Data.ZMod.Basic

namespace AperyTowerMatrix
open Matrix AperyScaleSeven AperyReflection

/-- The transpose and the two transfer equations imply telescoping
over any coefficient ring where m vanishes. -/
theorem trace_vanishing {R : Type*} [CommRing R] (m : ℕ) (hm : (m:R)=0)
    (A : R → Matrix (Fin 2) (Fin 2) R) (w : ℕ → Fin 2 → R)
    (symm : ∀ x, (A x).transpose=A (-1-x))
    (next : ∀ n : ℕ, (A (n:R)).mulVec (w n) = (n+1:R)^2 • w (n+1))
    (h : ℕ) (le : h≤m) : (h:R)^2 * dotProduct (w h) (w (m-h))=0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    let j := m-(h+1)
    have hj : h+1+j=m := by dsimp [j]; omega
    have hj' : m-h=j+1 := by omega
    have cm : (h:R)+1+j=0 := by exact_mod_cast congrArg (fun n : ℕ => (n:R)) hj |>.trans hm
    have ej : (-1-(h:R))=(j:R) := by linear_combination -cm
    have tr : (A (h:R)).transpose=A (j:R) := (symm _).trans (congrArg A ej)
    have z := ih (by omega)
    rw [hj'] at z
    change ((h+1:ℕ):R)^2 * dotProduct (w (h+1)) (w j)=0
    rw [Nat.cast_succ]
    calc
      _ = dotProduct ((A (h:R)).mulVec (w h)) (w j) := by rw [next,smul_dotProduct,smul_eq_mul]
      _ = dotProduct (w h) ((A (j:R)).mulVec (w j)) := by
        rw [← tr,dotProduct_mulVec,vecMul_transpose]
      _ = (j+1:R)^2 * dotProduct (w h) (w (j+1)) := by rw [next,dotProduct_smul,smul_eq_mul]
      _ = 0 := by rw [show (j+1:R)^2=(h:R)^2 by rw [← ej]; ring,z]

private def residues (m n : ℕ) : Fin 2 → ZMod m := ![↑(BN n), if n=0 then 0 else ↑(BN (n-1))]

/-- R1 at scale zero, with arbitrary integer modulus m, for the genuine
Apéry vectors (including the assigned vector at the origin). -/
theorem initial_trace (m h : ℕ) (le : h≤m) :
    (h:ZMod m)^2 * dotProduct (residues m h) (residues m (m-h)) = 0 := by
  apply trace_vanishing m (ZMod.natCast_self m) step _ step_transpose _ h le
  intro n
  cases n with
  | zero =>
    ext i
    fin_cases i <;> norm_num [step,residues,BN,mulVec,dotProduct,Fin.sum_univ_two,
      Nat.choose,Finset.sum_range_succ]
  | succ n =>
    have eqn := congrArg (Nat.cast : ℕ → ZMod m) (bn_rec n)
    push_cast at eqn
    ext i
    fin_cases i <;> simp [step,residues,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
      linear_combination (norm := ring) -eqn

#print axioms trace_vanishing
#print axioms initial_trace
end AperyTowerMatrix
