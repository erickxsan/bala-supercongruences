import AperyTowerSevenRank
import AperyTowerDeterminant

namespace AperyTowerMatrix.Seven
open Matrix Finset Polynomial AperyScaleSeven AperyExpTransport AperyBernoulli OeisA363986Part23
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def adj {K : Type*} [CommRing K] (H L : Matrix (Fin 2) (Fin 2) K) : Entry → K :=
  fun e => if e.1=0 then (if e.2=0 then H 1 1 else -L 1 0)
    else (if e.2=0 then -H 0 1 else L 0 0)

private theorem det_samples (a n : ℕ) :
    (normalized (n:ℚ) (7^a-1)).det= -(n:ℚ)^2*(n+1)^2 := by
  have pos : 0<7^a := pow_pos (by decide) _
  apply det_normalized
  · rw [Nat.sub_add_cancel pos]
    exact Odd.pow (by decide : Odd 7)
  · rw [Nat.cast_sub pos,Nat.cast_one,sub_add_cancel]
    positivity
  · have f {x : ℚ} (hx : 0≤x) (k : ℕ) : 0<factors x k := by
      induction k with
      | zero => simp [factors]
      | succ k ih => rw [factors]; positivity
    exact (f (by positivity) _).ne'

private theorem adj_zero (H L B : Matrix (Fin 2) (Fin 2) ℚ) (h : H.det=L.det)
    (c z : ℚ) (hc : c≠0) (repr : z • (H-L)=c • B) :
    ∑ e : Entry, adj H L e * B e.1 e.2=0 := by
  have eqn (i j) := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A i j) repr
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply] at eqn
  apply mul_left_cancel₀ hc
  simp [Fintype.sum_prod_type,Fin.sum_univ_two,adj,Matrix.det_fin_two,-mul_eq_zero] at h ⊢
  linear_combination z*h-H 1 1*eqn 0 0+L 1 0*eqn 0 1+H 0 1*eqn 1 0-L 0 0*eqn 1 1

private theorem rep_neg {v : ℚ} {x : ZMod 7} (r : represents 7 v x) : represents 7 (-v) (-x) := by
  simpa using rep_mul (rep_int (-1)) r

/-- Exact linearization of the two-by-two determinant across consecutive
scales supplies the four extra rational test rows. -/
theorem promote_seven (a : ℕ) (P : Matrix (Fin 2) (Fin 2) ℤ[X]) (den : ℕ → ℤ)
    (repr : ∀ n : ℕ, ((7:ℚ)^2*(den n:ℚ)) •
      (normalized (n:ℚ) (7^(a+1)-1)-normalized (n:ℚ) (7^a-1)) =
        (7:ℚ)^(3*a) • (fun i j => (((P i j).eval (7*(n:ℤ)):ℤ):ℚ) : Matrix (Fin 2) (Fin 2) ℚ))
    (low : ∀ (n : ℕ) i j, represents 7 (normalized (n:ℚ) (7^a-1) i j) (step (n:ZMod 7) i j))
    (high : ∀ (n : ℕ) i j, represents 7 (normalized (n:ℚ) (7^(a+1)-1) i j) (step (n:ZMod 7) i j)) :
    ∀ i j d, (7:ℤ)^5 ∣ (P i j).coeff d*7^d := by
  let L := fun n : ℕ => normalized (n:ℚ) (7^a-1)
  let H := fun n : ℕ => normalized (n:ℚ) (7^(a+1)-1)
  let W := fun (i : Fin 20) (e : Entry) =>
    if i.val<16 then (if e.1.val=i.val%2 then (sample (7^(a+1)) (node i) (e.2=0):ℚ) else 0)
    else adj (H (node i)) (L (node i)) e
  have wrep (i : Fin 20) (e : Entry) : represents 7 (W i e) (weight i e) := by
    by_cases h : i.val<16
    · simp only [W,weight,if_pos h]
      by_cases hrow : e.1.val=i.val%2
      · simp only [if_pos hrow]
        have npos : 0 < node i := by simp [node,h]; split <;> omega
        have nle : node i ≤ 14 := by simp [node,h]; split <;> omega
        have vals (k : ℕ) (hk : k≤14) : AperyReflection.BN k = AperyRank.bv k := by
          have b := AperyRank.apery_values k hk
          simp only [AperyInputs.B] at b
          exact_mod_cast b
        have res := rep_int (sample (7^(a+1)) (node i) (e.2=0))
        rw [sample_residue (by decide : 7 ≤ 7) _ _ npos] at res
        by_cases j : e.2=0 <;> simpa [sample,j,vals _ nle,vals _ (show node i-1≤14 by omega)] using res
      · simpa only [if_neg hrow] using (rep_zero (p:=7))
    · obtain ⟨r,j⟩ := e
      fin_cases r <;> fin_cases j <;> simp [weight,W,h,adj] <;>
        first | simpa [step,H,L] using high (node i) 1 1
              | simpa [step,H,L] using low (node i) 0 0
              | simpa [step,H,L] using rep_neg (low (node i) 1 0)
              | simpa [step,H,L] using rep_neg (high (node i) 0 1)
  have ww (i : Fin 20) : pDvdRat 7 5 (∑ e : Entry, W i e*((P e.1 e.2).eval (7*(node i:ℤ)):ℤ)) := by
    by_cases h : i.val<16
    · have hn : 1≤node i := by simp [node,h]; split <;> omega
      have hl : node i ≤ 14 := by simp [node,h]; split <;> omega
      have act := action_sample (p:=7) (by decide) a 14 P den (fun n _ _ i j => rep_integral (low n i j))
        (fun n _ _ => repr n)
      rcases (show i.val%2=0 ∨ i.val%2=1 by omega) with z|z
      · simpa [W,h,z,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using pDvdRat_of_int _ (act 0 _ hn hl)
      · simpa [W,h,z,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using pDvdRat_of_int _ (act 1 _ hn hl)
    · simp only [W,if_neg h]
      rw [adj_zero _ _ _ ((det_samples (a+1) _).trans (det_samples a _).symm) _ _
        (pow_ne_zero _ (by norm_num : (7:ℚ)≠0)) (repr (node i))]
      exact pDvdRat_zero .. 
  intro i j d
  exact detect (fun e => P e.1 e.2) W wrep ww (i,j) d

#print axioms promote_seven
end AperyTowerMatrix.Seven
