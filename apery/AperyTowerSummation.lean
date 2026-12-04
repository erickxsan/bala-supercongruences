import AperyTowerPrefactorEval

namespace AperyTowerTriangular
open Finset AperyTowerHarmonic AperyLiftLocal AperyBernoulli OeisA363986Part23

/-- Discrete summation by parts, including both endpoint contributions. -/
theorem prefix_parts {R : Type*} [CommRing R] (P U : ℕ → R) (t : ℕ) :
    ∑ j ∈ range t, P j*(U (j+1)-U j) =
      P t*U t-P 0*U 0+∑ j ∈ range t, (P j-P (j+1))*U (j+1) := by
  induction t with
  | zero => simp
  | succ t ih => rw [sum_range_succ,ih,sum_range_succ (f:=fun j => (P j-P (j+1))*U (j+1))]; ring

/-- The exact average identity used by R13. The integral divided
difference is evaluated even for the last argument x=1. -/
theorem prefix_average {R : Type*} [CommRing R] (P V : ℕ → R) (t : ℕ)
    (end_zero : P t=0) (diff : ∀ j<t, (j+1:R)*(P j-P (j+1))=(t:R)*P j*V j) :
    ∑ j ∈ range t, P j = (t:R)*∑ j ∈ range t, P j*V j := by
  have h := prefix_parts P (fun i => (i:R)) t
  simp only [Nat.cast_succ,add_sub_cancel_left,mul_one,end_zero,zero_mul,Nat.cast_zero,mul_zero,
    sub_zero,zero_add] at h
  rw [h,mul_sum]
  exact sum_congr rfl (fun j hj => by rw [mul_comm, diff j (mem_range.mp hj),mul_assoc])

variable {p : ℕ} [Fact p.Prime]

/-- After weighting by t/l the error in the unit-square prefix has a
uniform extra digit for every l, including l=t. -/
theorem weighted_square_prefix (hp : 7 ≤ p) (a l : ℕ) (hl : 0 < l) :
    pDvdRat p (a+2) (((p:ℚ)^a/l)*(units p 2 (p*l)-(l:ℚ)*units p 2 p)) := by
  let b := padicValNat p l
  obtain ⟨j,hj⟩ := (pow_padicValNat_dvd (p:=p) (n:=l))
  have base := square_prefix hp b j
  have eqn : p^(b+1)*j=p*l := by rw [hj,pow_succ']; ring
  rw [eqn] at base
  have lj : (l:ℚ)=(j:ℚ)*(p:ℚ)^b := by exact_mod_cast hj.trans (Nat.mul_comm ..)
  rw [←lj] at base
  have v := pDvdRat_div_nat (Fact.out : p.Prime) hl (le_refl (padicValNat p l))
    (show b≤a+(b+2) by omega) (pDvdRat_mul (prime_power (p:=p) a) base)
  convert pDvdRat_mono (show a+2 ≤ a+(b+2)-b by omega) v using 1
  ring

def squareSum (p N : ℕ) [Fact p.Prime] : localRat p :=
  ∑ i ∈ range N, (unitInverse p i)^2

private theorem square_val (N : ℕ) : (squareSum p N : ℚ)=units p 2 N := by
  change (localRat p).subtype (∑ i ∈ range N, (unitInverse p i)^2)=_
  rw [map_sum,units]
  apply sum_congr rfl
  intro i _
  by_cases h : p∣i <;> simp [term,unitInverse,h]

/-- The replacement of each unit block by its constant square digit
in the R13 weighted sum. The error is divisible by p^(a+2) before
multiplication by m². The multiplier hypothesis says the prefix
difference contains t/l, also for l=t. -/
theorem replace_unit_blocks {R : Type*} [CommRing R] (f : localRat p →+* R)
    (hp : 7 ≤ p) (a : ℕ) (P : ℕ → R)
    (last : P (p^a)=0)
    (diff : ∀ j < p^a, ∃ (x : localRat p) (c : R),
      (x:ℚ)=(p:ℚ)^a/(j+1) ∧ P j-P (j+1)=f x*c) :
    (p:R)^(a+2) ∣ ∑ j ∈ range (p^a), P j*
      (f (squareSum p (p*(j+1)))-f (squareSum p (p*j))-f (squareSum p p)) := by
  let U := fun j : ℕ => squareSum p (p*j) - (j:localRat p)*squareSum p p
  have eqn (j : ℕ) : f (U (j+1))-f (U j) =
      f (squareSum p (p*(j+1)))-f (squareSum p (p*j))-f (squareSum p p) := by
    simp only [U,map_sub,map_mul,map_natCast,Nat.cast_succ,map_add,map_one]
    ring
  simp_rw [←eqn]
  rw [prefix_parts P (fun j => f (U j)) (p^a),last,zero_mul]
  have z : U 0=0 := by simp [U,squareSum]
  rw [z,map_zero,mul_zero,sub_zero,zero_add]
  apply Finset.dvd_sum
  intro j hj
  obtain ⟨x,c,hx,hc⟩ := diff j (mem_range.mp hj)
  have w := weighted_square_prefix hp a (j+1) (by omega)
  have loc : pDvdRat p (a+2) ((x*U (j+1):localRat p):ℚ) := by
    change pDvdRat p _ ((x:ℚ)*((squareSum p (p*(j+1)):ℚ)-((j+1:ℕ):ℚ)*(squareSum p p:ℚ)))
    rw [hx,square_val,square_val]
    simpa only [Nat.cast_succ] using w
  obtain ⟨v,hv⟩ := local_dvd _ _ loc
  refine ⟨f v*c,?_⟩
  rw [hc,show f x*c*f (U (j+1))=f (x*U (j+1))*c by rw [map_mul]; ring,
    hv,map_mul,map_pow,map_natCast,mul_assoc]

#print axioms prefix_average
#print axioms weighted_square_prefix
#print axioms replace_unit_blocks
end AperyTowerTriangular
