import AperyTowerR13Multiple

namespace AperyTowerHarmonic
open Finset AperyBernoulli AperyTowerTriangular AperyLiftLocal OeisA363986Part23

variable {p : ℕ} [Fact p.Prime]

def nestedSum (p : ℕ) [Fact p.Prime] : localRat p := ∑ j ∈ range p,
  (unitInverse p j)^2*∑ i ∈ range j, unitInverse p i

private theorem inv_proper (k : ℕ) (lt : k < p) : (unitInverse p k:ℚ)=(k:ℚ)⁻¹ := by
  by_cases z : k=0
  · simp [z,unitInverse]
  · simp [unitInverse,Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) lt]

private theorem nested_val : (nestedSum p:ℚ)=doubleSum p := by
  change (localRat p).subtype _=_
  rw [nestedSum,doubleSum,map_sum]
  apply sum_congr rfl
  intro j hj
  have jl := mem_range.mp hj
  simp only [map_mul,map_pow,map_sum]
  change ((unitInverse p j:ℚ)^2)*_=_
  rw [inv_proper j jl]
  congr 1
  exact sum_congr rfl (fun k hk => inv_proper k (lt_trans (mem_range.mp hk) jl))

private theorem unit_square_val : (squareSum p p:ℚ)=powerSum 2 (p-1) := by
  let g := fun j : ℕ => ((j:ℚ)⁻¹)^2
  change (localRat p).subtype _=_
  rw [squareSum,map_sum,show range p=range ((p-1)+1) by rw [Nat.sub_add_cancel (Fact.out : p.Prime).pos]] 
  rw [sum_range_succ']
  simp only [map_pow,show unitInverse p 0=0 by simp [unitInverse],map_zero,zero_pow (by decide : 2≠0),add_zero]
  unfold powerSum
  apply sum_congr rfl
  intro j hj
  have e := inv_proper (p:=p) (j+1) (by have := mem_range.mp hj; omega)
  change ((unitInverse p (j+1):ℚ)^2)=_
  simpa only [invAt,Nat.cast_succ] using congrArg (fun q : ℚ => q^2) e

private theorem square_units : (squareSum p p:ℚ)=units p 2 p := by
  change (localRat p).subtype _=_
  rw [squareSum,units,map_sum]
  apply sum_congr rfl
  intro j _
  by_cases d : p∣j <;> simp [unitInverse,term,d]

variable {R : Type*} [CommRing R]

/-- The unit-square moment, with the factor t from summation by parts, has
the same coefficient z as the weighted proper prefixes. -/
theorem square_moment (f : localRat p →+* R) (hp : 7≤p) (a : ℕ) :
    (p:R)^(2*(a+1))*f (squareSum p p)*(p:R)^a = -2*f (prefactorDigit hp a) := by
  have e : (p:localRat p)^(2*(a+1))*squareSum p p*(p:localRat p)^a = -2*prefactorDigit hp a := by
    apply Subtype.ext
    change (p:ℚ)^_*(squareSum p p:ℚ)*(p:ℚ)^_= -2*(-((p:ℚ)^(2*(a+1)+a)*units p 2 p)/2)
    rw [square_units,pow_add (p:ℚ) (2*(a+1)) a]
    ring
  simpa only [map_mul,map_pow,map_natCast,map_neg,map_ofNat] using congrArg f e

/-- The double harmonic sum in each unit block equals 3h₂/2 at its
needed precision. Multiplying by m³ avoids division by p in the target algebra. -/
theorem nested_moment (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) :
    (p:R)^(3*(a+1))*f (nestedSum p)= -3*f (prefactorDigit hp a) := by
  have z := pDvdRat_add (pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) 1) (pDvdRat_of_int_zero p 2)) (double_bernoulli hp))
    (pDvdRat_neg (inverse_square_bernoulli hp))
  have hp2 : pDvdRat p 2 ((p:ℚ)*2*doubleSum p-3*powerSum 2 (p-1)) := by
    convert z using 1
    push_cast
    ring
  have half := pDvdRat_inv_nat (p:=p) (d:=2) (by decide) ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)))
  have bd := pDvdRat_mul (pDvdRat_mul (prime_power (p:=p) (2*(a+1)+a)) half) hp2
  have H : f ((p:localRat p)^(3*(a+1))*nestedSum p+3*prefactorDigit hp a)=0 := by
    apply kill f _ _ prec
    change pDvdRat p _ ((p:ℚ)^_*(nestedSum p:ℚ)+3*(-((p:ℚ)^_*units p 2 p)/2))
    rw [nested_val,←square_units,unit_square_val]
    convert pDvdRat_mono (by omega : 3*(a+1)+1≤2*(a+1)+a+0+2) bd using 1
    rw [show 3*(a+1)=(2*(a+1)+a)+1 by omega,pow_succ]
    push_cast
    ring
  simp only [map_add,map_mul,map_pow,map_natCast,map_ofNat] at H
  linear_combination H

#print axioms nested_moment
end AperyTowerHarmonic
