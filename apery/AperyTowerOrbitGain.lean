import AperyTowerOrbit
import AperySignedInputs

namespace AperyTowerMatrix
open Matrix AperyReflection AperyDiagonal OeisA363986Part23

/-- The two Apéry coordinates are recovered integrally from the two
diagonal inputs for every positive index. -/
private theorem recover (n : ℕ) (hn : 0<n) :
    (BN n : ℚ) = input true n+2*(input false n:ℚ) ∧
    (BN (n-1) : ℚ) = 2*(input true n:ℚ)-input false n := by
  have f := AperyInputs.linear_input (n-1) false
  have t := AperyInputs.linear_input (n-1) true
  simp only [Nat.sub_add_cancel hn,Bool.false_eq_true,if_false,if_true,one_mul] at f t
  have bn (k : ℕ) : AperyInputs.B k = (BN k:ℚ) := by simp [AperyInputs.B,BN]
  simp only [bn] at f t
  constructor <;> linarith

variable {p : ℕ} [Fact p.Prime]

/-- Cubic comparison of both coordinates at successive scales, including
the exceptional initial vector at n=0. -/
theorem orbit_gain (hp : 7 ≤ p) (a n : ℕ) (i : Fin 2) :
    pDvdRat p (3*(a+1)) ((orbit (p^(a+1)*n)) i - (orbit (p^a*n)) i) := by
  let k := p^a*n
  by_cases hn : n=0
  · simp [hn,pDvdRat_zero]
  have hk : 0<k := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (Nat.pos_of_ne_zero hn)
  have hpk := Nat.mul_pos (Fact.out : p.Prime).pos hk
  have hd : p^a ∣ k := dvd_mul_right ..
  have v := (padicValNat_dvd_iff_le hk.ne').mp hd
  have vk : pDvdRat p a (k:ℚ) := pDvdRat_of_int (k:ℤ) (by exact_mod_cast hd)
  have diff (s : Bool) : pDvdRat p (3*(a+1)) ((input s (p*k):ℚ)-input s k) := by
    have hh := pDvdRat_mul (AperySigned.normalized_inputs_extra hp s k) vk
    have nz : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    simpa only [div_mul_cancel₀ _ nz] using pDvdRat_mono (by omega : 3*(a+1) ≤ 3+2*padicValNat p k+a) hh
  have h₁ := recover k hk
  have h₂ := recover (p*k) hpk
  rw [show p^(a+1)*n=p*k by dsimp only [k]; ring]
  fin_cases i
  · change pDvdRat p _ ((BN (p*k):ℚ)-BN k)
    rw [h₁.1,h₂.1]
    convert pDvdRat_add (diff true) (pDvdRat_add (diff false) (diff false)) using 1
    ring
  · change pDvdRat p _ ((if p*k=0 then 0 else (BN (p*k-1):ℚ))-
      (if k=0 then 0 else (BN (k-1):ℚ)))
    rw [if_neg hk.ne',if_neg hpk.ne',h₁.2,h₂.2]
    convert pDvdRat_sub (pDvdRat_add (diff true) (diff true)) (diff false) using 1
    ring

/-- At every positive scale the matrix difference acts cubically on the
high-scale orbit whenever the lower transfer is integral at the sample.
This is the evaluation used by the coefficient rank test. -/
theorem difference_on_orbit (hp : 7 ≤ p) (a n : ℕ)
    (integral : ∀ i j, pDvdRat p 0 (normalized (n:ℚ) (p^a-1) i j)) (i : Fin 2) :
    pDvdRat p (3*(a+1)) (((normalized (n:ℚ) (p^(a+1)-1) -
      normalized (n:ℚ) (p^a-1)).mulVec (orbit (p^(a+1)*n))) i) := by
  have hi := normalized_orbit n (p^(a+1)-1)
  have lo := normalized_orbit n (p^a-1)
  rw [Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos _)] at hi lo
  have m := pDvdRat_sum (s:=Finset.univ) (fun j _ => pDvdRat_mul (integral i j) (orbit_gain hp a n j))
  rw [zero_add] at m
  have v := pDvdRat_mul (pDvdRat_of_int_zero p (((n:ℤ)+1)^2)) (orbit_gain hp a (n+1) i)
  rw [zero_add] at v
  rw [sub_mulVec,Pi.sub_apply,hi,Pi.smul_apply,smul_eq_mul]
  convert pDvdRat_sub v m using 1
  push_cast
  have l := congrFun lo i
  simp only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul] at l ⊢
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  linear_combination -l

#print axioms orbit_gain
#print axioms difference_on_orbit
end AperyTowerMatrix
