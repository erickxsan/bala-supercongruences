import AperyTowerDeterminant
import AperyReflection

namespace AperyTowerMatrix
open Matrix AperyScaleSeven AperyReflection

def orbit (n : ℕ) : Fin 2 → ℚ := ![(BN n:ℚ), if n=0 then 0 else (BN (n-1):ℚ)]

theorem step_orbit (n : ℕ) :
    (step (n:ℚ)).mulVec (orbit n) = (n+1:ℚ)^2 • orbit (n+1) := by
  cases n with
  | zero =>
    ext i
    fin_cases i <;> norm_num [step,orbit,BN,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
      Nat.choose,Finset.sum_range_succ]
  | succ n =>
    have h : (n+2:ℚ)^2*(BN (n+2):ℚ) = (11*(n+1)*(n+2)+3)*(BN (n+1):ℚ)+(n+1)^2*(BN n:ℚ) :=
      by exact_mod_cast bn_rec n
    ext i
    fin_cases i <;> simp [step,orbit,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
      linear_combination (norm := ring) -h

theorem block_orbit (n k : ℕ) : (block (n:ℚ) k).mulVec (orbit n) =
    (factors (n:ℚ) k)^2 • orbit (n+k) := by
  induction k with
  | zero => simp [block,factors]
  | succ k ih =>
    rw [block,← Matrix.mulVec_mulVec,ih,Matrix.mulVec_smul,← Nat.cast_add,step_orbit,
      smul_smul,factors,Nat.cast_add]
    congr 1
    ring

theorem normalized_orbit (h k : ℕ) :
    (normalized (h:ℚ) k).mulVec (orbit ((k+1)*h)) =
      (h+1:ℚ)^2 • orbit ((k+1)*(h+1)) := by
  let n := (k+1)*h
  have nn : (n:ℚ)=(k+1:ℚ)*h := by simp [n]
  have pos (i : ℕ) : 0<factors (n:ℚ) i := by
    induction i with
    | zero => simp [factors]
    | succ i ih => rw [factors]; positivity
  dsimp only [normalized]
  rw [← nn,Matrix.smul_mulVec,block_orbit,smul_smul,factors]
  change _ • orbit (n+(k+1)) = _ • orbit _
  rw [show (k+1)*(h+1)=n+(k+1) by dsimp [n]; ring]
  congr 1
  field_simp [(pos k).ne',show (k+1:ℚ)≠0 by positivity]
  rw [nn]
  ring

#print axioms normalized_orbit
end AperyTowerMatrix
