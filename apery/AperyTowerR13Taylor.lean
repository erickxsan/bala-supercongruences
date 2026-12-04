import AperyTowerPrefixDigit

namespace AperyTowerTriangular
open Finset

variable {R : Type*} [CommRing R]

/-- Taylor data at zero through the orders needed at unit indices. The
remainders are integral at those arguments. -/
structure UnitTaylor (m r₁ f₂ f₃ : R) (v U F : ℕ → R) : Prop where
  ratio : ∀ i, ∃ h : R, U i=1+r₁*(m*v i)+(m*v i)^2*h
  value : ∀ i, ∃ h : R, F i=f₂*(m*v i)^2+f₃*(m*v i)^3+(m*v i)^4*h

private theorem first_product {m r₁ : R} (nil : m^4=0) (v U : ℕ → R)
    (ratio : ∀ i, ∃ h : R, U i=1+r₁*(m*v i)+(m*v i)^2*h) (n : ℕ) :
    m^3*(∏ i ∈ range n,U i)=m^3 ∧
    m^2*(∏ i ∈ range n,U i)=m^2+m^3*r₁*(∑ i ∈ range n,v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h,eh⟩ := ratio n
    let P := ∏ i ∈ range n,U i
    let S := ∑ i ∈ range n,v i
    change m^3*P=m^3 ∧ m^2*P=m^2+m^3*r₁*S at ih
    rw [prod_range_succ,sum_range_succ,eh]
    change m^3*(P*_) = _ ∧ m^2*(P*_) = m^2+m^3*r₁*(S+_)
    constructor
    · linear_combination (norm := ring) ih.1 + (P*r₁*v n+P*m*(v n)^2*h)*nil
    · linear_combination (norm := ring) ih.2+r₁*v n*ih.1+P*(v n)^2*h*nil

/-- Exact unit-index block formula in a ring where m⁴ vanishes. -/
theorem unit_taylor_block {m r₁ f₂ f₃ : R} {v U F : ℕ → R} (nil : m^4=0)
    (data : UnitTaylor m r₁ f₂ f₃ v U F) (p b : ℕ) :
    (∑ j ∈ range p, (∏ k ∈ range (p*b+j), U k)*F (p*b+j)) =
      f₂*m^2*(∑ j ∈ range p,(v (p*b+j))^2)+
      f₃*m^3*(∑ j ∈ range p,(v (p*b+j))^3)+
      f₂*r₁*m^3*(∑ j ∈ range p,(v (p*b+j))^2*∑ k ∈ range (p*b+j),v k) := by
  rw [mul_sum (range p),mul_sum (range p),mul_sum (range p),←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  let k := p*b+j
  obtain ⟨h,eh⟩ := data.value k
  obtain ⟨cube,square⟩ := first_product nil v U data.ratio k
  let P := ∏ i ∈ range k,U i
  change P*F k=_
  rw [eh]
  change m^3*P=m^3 at cube
  change m^2*P=_ at square
  dsimp only [k] at *
  linear_combination (norm := ring) f₂*(v (p*b+j))^2*square+f₃*(v (p*b+j))^3*cube+
    P*(v (p*b+j))^4*h*nil

#print axioms unit_taylor_block
end AperyTowerTriangular
