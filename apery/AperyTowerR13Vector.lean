import AperyTowerR13Product

namespace AperyTowerHarmonic
open AperyLiftLocal
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- The two factored expressions on the right of the terminating identities
preceding R15. The plus expression includes the endpoint of the prefactor. -/
noncomputable def triangularVector (f : localRat p →+* R) (a : ℕ) (A B D E : R) : R × R :=
  let G := rationalPrefactor f a A B D E
  let g := (1+A)*(1+B)*Ring.inverse ((1+(A-D))*(1+(B-E)))
  let u := triangularRatio A B D E
  (-g*(G*(1+scaleSum f a u (triangularPlus A B D E))),
    G*(1+scaleSum f a u (triangularMinus A B D E)))

theorem triangular_vector_digit (f : localRat p →+* R) (hp : 7≤p) (A B D E : R)
    (ur : IsUnit (ratioLinear A B D E)) :
    ∃ cPlus cMinus : R, ∀ a : ℕ, (p:R)^(3*(a+1)+1)=0 →
      let H := triangularVector f (a+1) A B D E
      let L := triangularVector f a A B D E
      let z := (p:R)^(3*a)*f (prefactorDigit hp 0)
      H.1-L.1=z*cPlus ∧ H.2-L.2=z*cMinus := by
  let g := (1+A)*(1+B)*Ring.inverse ((1+(A-D))*(1+(B-E)))
  let ratio := triangularRatio A B D E
  let plus := triangularPlus A B D E
  let minus := triangularMinus A B D E
  let r := ratioLinear A B D E
  let w := ratioSquares A B D E
  let c := Ring.inverse r
  let f₂ := -((1+A)+(1+B))+c*((1+A)*(1+B)-(1+A)-(1+B)-D*E)
  let q := (-2-3*r)*f₂+(r+w)*(plus 1-c)
  let q' := (-2-3*r)*((1+A)*(1+B))
  let v := fun x : R => x+x^2
  let b := v A+v B-v (A-D)-v (B-E)
  refine ⟨-g*(q+(1+plus 1)*b),q'+(1+minus 1)*b,?_⟩
  intro a prec H L z
  have tr : ∀ x : R,(p:R)∣x → (p:R)∣ratio x-1 := by
    intro x hx
    let T := rationalTaylor (p:=p) (R:=R) ⟨_,prec⟩ A B D E 0 0 (fun _ => 0) (by simp)
    rw [show ratio x=_ from T.ratio_eq _ hx]
    obtain ⟨k,hk⟩ := hx
    exact ⟨k*(r+x*T.ratioTail x),by linear_combination (norm := ring) (r+x*T.ratioTail x)*hk⟩
  have tp : ∀ x : R,(p:R)∣x → (p:R)∣plus x := by
    intro x hx
    obtain ⟨k,hk⟩ := hx
    refine ⟨-k*(1+x*(1+A))*(1+x*(1+B))*Ring.inverse (triangularDen D E x),?_⟩
    dsimp only [plus,triangularPlus]; rw [hk]; ring
  have tm : ∀ x : R,(p:R)∣x → (p:R)∣minus x := by
    intro x hx
    obtain ⟨k,hk⟩ := hx
    refine ⟨(1+A)*(1+B)*k*x*(1-x)*Ring.inverse (triangularDen D E x),?_⟩
    dsimp only [minus,triangularMinus]; rw [hk]; ring
  have pos := terminating_product_digit f hp a prec A B D E ratio plus q tr tp
    (plus_digit f hp a prec A B D E ur)
  have neg := terminating_product_digit f hp a prec A B D E ratio minus q' tr tm
    (minus_digit f hp a prec A B D E)
  refine ⟨?_,neg⟩
  change -g*(_*(1+scaleSum f (a+1) ratio plus))-(-g*(_*(1+scaleSum f a ratio plus)))=
    z*(-g*(q+(1+plus 1)*b))
  change _ = z*(q+(1+plus 1)*b) at pos
  linear_combination (norm := ring) -g*pos

#print axioms triangular_vector_digit
end AperyTowerHarmonic

