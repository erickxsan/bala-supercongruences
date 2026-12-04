import AperyTowerR13Multiple

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyTowerTriangular OeisA363986Part23
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Low-scale argument inclusive of the exceptional upper endpoint. -/
def inclusiveArgument (p : ℕ) [Fact p.Prime] (a l : ℕ) : localRat p :=
  if l=p^a then 1 else argument p a l

theorem inclusive_value (a l : ℕ) (hl : 0 < l) (le : l≤p^a) :
    (inclusiveArgument p a l : ℚ)=(p:ℚ)^a/l := by
  rcases le.eq_or_lt with e|e
  · simp [inclusiveArgument,e,div_self (pow_ne_zero _ (show (p:ℚ)≠0 by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  · simp [inclusiveArgument,e.ne,argument,hl,e]

/-- The multiple-index part of R13 summed over the whole lower scale.
P is the prefix before the current factor and G is the integral multiplier
in F(x)=x² G. Its value at the last index is retained exactly. -/
theorem multiple_contribution (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) (A B D E f₂ : R) (P G : ℕ → R)
    (pref : ∀ i < p^a, (p:R)∣P i-1)
    (proper : ∀ i, i+1 < p^a → (p:R)∣G i-f₂) :
    let z := f (prefactorDigit hp a)
    let r₁ := -1+(1+A)+(1+B)-D-E
    let w₂ := 1+(1+A)^2+(1+B)^2-D^2-E^2
    let x := fun i => f (inclusiveArgument p a (i+1))
    (∑ i ∈ range (p^a), P i*G i*(x i)^2*(rationalPrefix f a (i+1) A B D E-1)) =
      z*((((p^a-1:ℕ):R)*r₁*f₂)+(r₁+w₂)*G (p^a-1)) := by
  intro z r₁ w₂ x
  have zero := digit_annihilates_prime f hp a prec
  change z*(p:R)=0 at zero
  have elim {u v : R} (dv : (p:R)∣u-v) : z*u=z*v := by
    obtain ⟨t,h⟩ := dv
    linear_combination z*h+t*zero
  have each (i : ℕ) (il : i < p^a) :
      P i*G i*(x i)^2*(rationalPrefix f a (i+1) A B D E-1) =
        z*G i*(r₁+x i*w₂) := by
    have w := weighted_rational_prefix f hp a (i+1) (Nat.succ_pos _) il
      (inclusiveArgument p a (i+1)) (inclusive_value _ _ (Nat.succ_pos _) il) prec A B D E
    dsimp only at w
    change (x i)^2*_ = z*_ at w
    have base := elim (pref i il)
    rw [mul_one] at base
    dsimp only [r₁,w₂]
    linear_combination (norm := ring) P i*G i*w+
      G i*((-1+(1+A)+(1+B)-D-E)+x i*(1+(1+A)^2+(1+B)^2-D^2-E^2))*base
  rw [sum_congr rfl (fun i hi => each i (mem_range.mp hi))]
  let n := p^a-1
  have last : n+1=p^a := Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos a)
  have endx : x n=1 := by simp [x,last,inclusiveArgument]
  rw [show range (p^a)=range (n+1) by rw [last],sum_range_succ,endx,one_mul]
  have pr (i : ℕ) (hi : i ∈ range n) : z*G i*(r₁+x i*w₂)=z*f₂*r₁ := by
    have lt : i+1 < p^a := by have := mem_range.mp hi; omega
    have div := local_dvd (inclusiveArgument p a (i+1)) 1 (by
      rw [inclusive_value _ _ (Nat.succ_pos _) lt.le]
      exact proper_argument (Nat.succ_pos _) lt)
    obtain ⟨u,hu⟩ := div
    have eqn : z*x i=0 := by
      dsimp only [x]
      rw [hu,pow_one,map_mul,map_natCast,←mul_assoc,zero,zero_mul]
    linear_combination (norm := ring) r₁*(elim (proper i lt))+G i*w₂*eqn
  rw [sum_congr rfl pr,sum_const,card_range,nsmul_eq_mul]
  dsimp only [n]
  ring

#print axioms multiple_contribution
end AperyTowerHarmonic
