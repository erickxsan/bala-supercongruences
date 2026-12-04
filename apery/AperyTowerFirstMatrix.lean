import AperyTowerSamples
import AperyTowerInterior
import AperyHarmonicSums
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace AperyTowerMatrix
open Matrix Finset Polynomial AperyScaleSeven OeisA363986Part23

private def scaledStep {R : Type*} [CommRing R] (p y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![11*y*(y+p)+3*p^2,y^2;(y+p)^2,0]

private theorem scaled_at {R : Type*} [CommRing R] (p t : R) :
    scaledStep p (p*t)=p^2 • step t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [scaledStep,step] <;> ring

/-- Numerator before substituting y=pt. This form accounts for the
two powers lost in the normalization even in degrees zero and one. -/
def firstNumerator {R : Type*} [CommRing R] (p : ℕ) (y : R) :=
  block y p - (factors y (p-1))^2 • scaledStep (p:R) y

theorem map_block {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (y : R) (k : ℕ) : f.mapMatrix (block y k)=block (f y) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block,map_mul,ih,block]
    congr 1
    ext i j
    change f (step (y+k) i j) = step (f y+k) i j
    fin_cases i <;> fin_cases j <;> norm_num [step,map_ofNat]

theorem map_factors {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (y : R) (k : ℕ) : f (factors y k)=factors (f y) k := by
  induction k with
  | zero => simp [factors]
  | succ k ih => simp [factors,ih]

private theorem map_first {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : ℕ) (y : R) (i j : Fin 2) :
    f (firstNumerator p y i j) = firstNumerator p (f y) i j := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) S => M i j) (map_block f y p)
  change f (block y p i j) = _ at h
  simp only [firstNumerator,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,map_sub,map_mul,
    map_pow,map_factors,h]
  congr 1
  fin_cases i <;> fin_cases j <;> norm_num [scaledStep,map_ofNat]

private theorem factors_pos (x : ℚ) (hx : 0≤x) (k : ℕ) : 0<factors x k := by
  induction k with
  | zero => simp [factors]
  | succ k ih => rw [factors]; positivity

private theorem first_at_sample {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (n : ℕ) (hn : 0<n)
    (i : Fin 2) :
    (p:ℤ)^5 ∣ firstNumerator p ((p:ℤ)*n) i 0*sample p n true +
      firstNumerator p ((p:ℤ)*n) i 1*sample p n false := by
  have base : normalized (n:ℚ) 0=step (n:ℚ) := by simp [normalized,factors,block]
  have ints (i j : Fin 2) : pDvdRat p 0 (normalized (n:ℚ) (p^0-1) i j) := by
    simp only [pow_zero,Nat.sub_self,base]
    convert pDvdRat_of_int_zero p (step (n:ℤ) i j) using 1
    fin_cases i <;> fin_cases j <;> simp [step]
  have d := difference_on_orbit hp 0 n ints i
  simp only [Nat.zero_add,pow_one,pow_zero,Nat.sub_self,base] at d
  let y := (p:ℚ)*n
  let F := factors y (p-1)
  have fz : pDvdRat p 0 F := by
    have hm := map_factors (Int.castRingHom ℚ) ((p:ℤ)*n) (p-1)
    convert pDvdRat_of_int_zero p (factors ((p:ℤ)*n) (p-1)) using 1
    simpa [y,F] using hm.symm
  have nz : (p:ℚ)*F ≠ 0 := mul_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    (factors_pos y (by dsimp [y]; positivity) _).ne'
  have norm : normalized (n:ℚ) (p-1) = (((p:ℚ)*F)^2)⁻¹ • block y p := by
    unfold normalized
    rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one,sub_add_cancel]
  have ident : firstNumerator p y =
      ((p:ℚ)*F)^2 • (normalized (n:ℚ) (p-1)-step (n:ℚ)) := by
    rw [norm,smul_sub,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ nz),one_smul,firstNumerator,scaled_at]
    simp [F,smul_smul,mul_pow,mul_comm]
  have h := pDvdRat_mul (pDvdRat_pow (pDvdRat_mul (AperyBernoulli.prime_power (p:=p) 1) fz) 2) d
  rw [pow_one] at h
  have hq : pDvdRat p 5 (((firstNumerator p y).mulVec (orbit (p*n))) i) := by
    simpa only [ident,smul_mulVec,Pi.smul_apply,smul_eq_mul] using h
  apply int_dvd_of_pDvdRat
  have pn := (Nat.mul_pos (Fact.out : p.Prime).pos hn).ne'
  simp only [Int.cast_add,Int.cast_mul]
  have mc (j : Fin 2) : ((firstNumerator p ((p:ℤ)*n) i j : ℤ) : ℚ) = firstNumerator p y i j := by
    exact (map_first (Int.castRingHom ℚ) p ((p:ℤ)*n) i j).trans (by simp [y])
  rw [mc 0,mc 1]
  simpa [mulVec,dotProduct,Fin.sum_univ_two,sample,orbit,pn] using hq

/-- At every ordinary prime the two cleared rows have content at least
p^5 after the change of variable y=pt. The target ring may itself be
a polynomial ring or a ring of finite characteristic. -/
private theorem ordinary_content {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) {R : Type*} [CommRing R]
    (t : R) (i j : Fin 2) : (p:R)^5 ∣ firstNumerator p ((p:R)*t) i j := by
  let P := firstNumerator p (X : ℤ[X])
  have ev (n : ℕ) (k : Fin 2) :
      (P i k).eval ((p:ℤ)*n)=firstNumerator p ((p:ℤ)*n) i k := by
    simpa [P] using map_first (evalRingHom ((p:ℤ)*n)) p X i k
  have detected := detect_weighted_coefficients hp 1 (P i 0) (P i 1) (by
    intro n hn _
    simpa only [ev,pow_one] using first_at_sample (by omega : 7 ≤ p) n hn i)
  have coeff (d : ℕ) : (p:ℤ)^5 ∣ (P i j).coeff d*(p:ℤ)^d := by
    fin_cases j
    · exact (detected d).1
    · exact (detected d).2
  let f := eval₂RingHom (Int.castRingHom R) ((p:R)*t)
  have same : f (P i j) = firstNumerator p ((p:R)*t) i j := by
    simpa [P,f] using map_first f p X i j
  rw [←same,as_sum_range_C_mul_X_pow (P i j),map_sum]
  apply Finset.dvd_sum
  intro d _
  obtain ⟨k,hk⟩ := coeff d
  have eqn := congrArg (Int.castRingHom R) hk
  simp only [map_mul,map_pow,map_natCast,Int.coe_castRingHom] at eqn
  refine ⟨(k:R)*t^d,?_⟩
  simp only [f,map_mul,map_pow,coe_eval₂RingHom,eval₂_C,eval₂_X,Int.coe_castRingHom,mul_pow]
  rw [←mul_assoc,eqn,mul_assoc]

/-- The exact first numerator has the required content already over
the integers. The exceptional prime uses the explicit polynomial
certificate; the ordinary primes use the two sampled rows. -/
theorem first_content {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) {R : Type*} [CommRing R]
    (t : R) (i j : Fin 2) : (p:R)^5 ∣ firstNumerator p ((p:R)*t) i j := by
  by_cases seven : p=7
  · subst p
    have h := initial t
    have cleared : block (7*t) 7 = (49*(factors (7*t) 6)^2) • step t+(7:R)^5 • quotient t := by
      simp only [block,mul_one,add_zero,Nat.cast_ofNat,Nat.cast_zero,Matrix.mul_assoc] at *
      simp only [factors,Nat.cast_ofNat,Nat.cast_zero,add_zero,mul_one]
      convert h using 3 <;> ring
    refine ⟨quotient t i j,?_⟩
    simp only [firstNumerator,Nat.cast_ofNat,scaled_at,cleared,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.add_apply,smul_eq_mul]
    norm_num
    ring
  apply ordinary_content _ t i j
  have prime := (Fact.out : p.Prime)
  by_contra!
  interval_cases p <;> norm_num at *

/-- The first relative descent, coefficientwise at every finite
precision, for all primes at least seven. The identity keeps the
nonunit normalization factor p² on both sides. -/
theorem first_descent {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (N : ℕ) (t : (ZMod (p^N))[X]) :
    ∃ D : Matrix (Fin 2) (Fin 2) ((ZMod (p^N))[X]),
      block ((p:(ZMod (p^N))[X])*t) p =
        ((p:(ZMod (p^N))[X])^2 * (factors ((p:(ZMod (p^N))[X])*t) (p-1))^2) •
          (step t+(p:(ZMod (p^N))[X])^3 • D) := by
  let R := (ZMod (p^N))[X]
  let c : R := (factors ((p:R)*t) (p-1))^2
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp ((interior_unit p N t).pow 2)
  change c*u=1 at hu
  choose D hD using first_content hp t
  refine ⟨u • D,?_⟩
  apply Matrix.ext
  intro i j
  have h := hD i j
  simp only [firstNumerator,scaled_at,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h
  change block ((p:R)*t) p i j - c*((p:R)^2*step t i j) = _ at h
  change block ((p:R)*t) p i j = ((p:R)^2*c)*(step t i j+(p:R)^3*(u*D i j))
  linear_combination (norm := ring) h-(p:R)^5*D i j*hu

/-- In characteristic zero the correction at the first scale is exactly
p³ times an integer polynomial matrix divided by the square of the
interior denominator. The numerator is independent of the argument. -/
theorem normalized_first_descent {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (K : Type*) [Field K] [CharZero K] :
    ∃ D : Matrix (Fin 2) (Fin 2) ℤ[X], ∀ t : K, factors ((p:K)*t) (p-1) ≠ 0 →
      normalized t (p-1) - step t =
        (((p:K)^3 / (factors ((p:K)*t) (p-1))^2)) •
          (eval₂RingHom (Int.castRingHom K) t).mapMatrix D := by
  choose D hD using first_content hp (X:ℤ[X])
  refine ⟨D,?_⟩
  intro t ht
  let f := eval₂RingHom (Int.castRingHom K) t
  apply Matrix.ext
  intro i j
  have h := congrArg f (hD i j)
  rw [map_first] at h
  have fx : f X=t := by simp [f]
  simp only [map_mul,map_pow,map_natCast,fx] at h
  simp only [firstNumerator,scaled_at,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at h
  dsimp only [normalized]
  rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one,sub_add_cancel]
  change (((p:K)*factors ((p:K)*t) (p-1))^2)⁻¹*block ((p:K)*t) p i j - step t i j =
    ((p:K)^3 / (factors ((p:K)*t) (p-1))^2)*f (D i j)
  have nz : (p:K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp [nz,ht]
  linear_combination (norm := ring) h

#print axioms normalized_first_descent
#print axioms first_content
#print axioms first_descent
#print axioms first_at_sample
end AperyTowerMatrix
