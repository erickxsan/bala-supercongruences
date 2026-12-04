import AperyTowerOrbitGain
import AperyTowerRank
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace AperyTowerMatrix
open Matrix Finset Polynomial AperyRank AperyReflection OeisA363986Part23

/-- Columns of the two Apéry coordinates used for exact integer sampling. -/
def sample (q n : ℕ) (first : Bool) : ℤ :=
  if first then (BN (q*n):ℤ) else (BN (q*n-1):ℤ)

variable {p : ℕ} [Fact p.Prime]

theorem sample_residue (hp : 7 ≤ p) (e n : ℕ) (hn : 0<n) (s : Bool) :
    (sample (p^e) n s : ZMod p) = (sample 1 n s : ZMod p) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [←ih,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have step (i : Fin 2) := pDvdRat_mono (by omega : 1 ≤ 3*(e+1)) (orbit_gain hp e n i)
    have pos (k : ℕ) := (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos k) hn).ne'
    rw [←pow_one (p:ℤ)]
    apply int_dvd_of_pDvdRat
    cases s
    · simpa [sample,orbit,pos] using step 1
    · simpa [sample,orbit] using step 0

private def samples (q : ℕ) : Matrix (Fin 11) (Fin 10) ℤ := fun i j =>
  ((i.val+1:ℕ):ℤ)^(j.val%5)*sample q (i.val+1) (j.val<5)

private theorem rank_samples (hp : 11 ≤ p) (e N : ℕ) (x : Fin 10 → ℤ)
    (h : ∀ i, (p:ℤ)^N ∣ (samples (p^e) *ᵥ x) i) : ∀ j, (p:ℤ)^N ∣ x j := by
  apply AperyTowerRank.ordinary_rows hp _ _ N x h
  ext i j
  have vals (k : ℕ) (hk : k≤14) : BN k = bv k := by
    have v := apery_values k hk
    have b : AperyInputs.B k=(BN k:ℚ) := by simp [BN,AperyInputs.B]
    rw [b] at v
    exact_mod_cast v
  simp only [Matrix.map_apply,Int.coe_castRingHom,samples,integerRows,Int.cast_mul,Int.cast_pow,
    Int.cast_natCast,sample_residue (by omega : 7 ≤ p) e (i.val+1) (by omega)]
  have il := i.isLt
  by_cases z : j.val<5 <;> simp [sample,z,vals _ (show i.val+1≤14 by omega),vals _ (show i.val≤14 by omega)]

omit [Fact p.Prime] in
theorem eval_tail (P : ℤ[X]) (n : ℤ) :
    (p:ℤ)^5 ∣ P.eval (p*n) - ∑ d ∈ range 5, P.coeff d * (p*n)^d := by
  rw [eval_eq_sum_range' (n:=5+(P.natDegree+1)) (by omega),sum_range_add,add_sub_cancel_left]
  apply Finset.dvd_sum
  intro i _
  rw [pow_add,mul_pow (p:ℤ) n 5]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _

/-- For the ordinary primes the actual orbits at any scale detect
each weighted coefficient through precision p^5. Both polynomials
may have arbitrary degree. -/
theorem detect_weighted_coefficients (hp : 11 ≤ p) (e : ℕ) (A B : ℤ[X])
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ 11 → (p:ℤ)^5 ∣
      A.eval (p*(n:ℤ))*sample (p^e) n true + B.eval (p*(n:ℤ))*sample (p^e) n false) :
    ∀ d, (p:ℤ)^5 ∣ A.coeff d*p^d ∧ (p:ℤ)^5 ∣ B.coeff d*p^d := by
  let x := fun j : Fin 10 => (if j.val<5 then A else B).coeff (j.val%5)*(p:ℤ)^(j.val%5)
  have check (i : Fin 11) : (p:ℤ)^5 ∣ (samples (p^e) *ᵥ x) i := by
    let n := i.val+1
    have bound := h n (by dsimp [n]; omega) (by dsimp [n]; omega)
    have tail (P : ℤ[X]) (s : Bool) := dvd_mul_of_dvd_left (eval_tail (p:=p) P (n:ℤ)) (sample (p^e) n s)
    have diff := dvd_sub bound (dvd_add (tail A true) (tail B false))
    refine dvd_trans (b:=_) diff (dvd_of_eq ?_)
    symm
    simp only [mulVec,dotProduct,samples,x]
    simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
    norm_num [n,sum_range_succ]
    ring
  have z := rank_samples hp e 5 x check
  intro d
  by_cases hd : d<5
  · have z1 := z ⟨d,by omega⟩
    have z2 := z ⟨5+d,by omega⟩
    simpa [x,hd,Nat.mod_eq_of_lt hd,show ¬5+d<5 by omega,Nat.add_mod] using And.intro z1 z2
  · exact ⟨dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _,
        dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩

#print axioms detect_weighted_coefficients
end AperyTowerMatrix
