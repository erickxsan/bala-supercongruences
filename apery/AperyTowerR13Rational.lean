import AperyTowerR13
import AperyTowerR13Linear

namespace AperyTowerHarmonic
open AperyLiftLocal
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def triangularDen (D E x : R) := (1+x*D)*(1+x*E)
def triangularNum (A B x : R) := (1-x)*(1+x*(1+A))*(1+x*(1+B))

noncomputable def triangularRatio (A B D E x : R) :=
  triangularNum A B x*Ring.inverse (triangularDen D E x)

noncomputable def triangularPlus (A B D E x : R) :=
  -x*(1+x*(1+A))*(1+x*(1+B))*Ring.inverse (triangularDen D E x)

noncomputable def triangularMinus (A B D E x : R) :=
  (1+A)*(1+B)*x^2*(1-x)*Ring.inverse (triangularDen D E x)

omit [Fact p.Prime] in
private theorem proper_den {x : R} (nil : IsNilpotent (p:R)) (hx : (p:R)∣x) (D E : R) :
    IsUnit (triangularDen D E x) := by
  obtain ⟨k,rfl⟩ := hx
  apply IsUnit.mul
  all_goals
    rw [mul_assoc]
    obtain ⟨n,hn⟩ := nil
    apply IsNilpotent.isUnit_one_add
    exact ⟨n,by rw [mul_pow,hn,zero_mul]⟩

/-- For a rational test with no constant or linear term, its two relevant
Taylor coefficients and integral remainder are obtained by clearing the
quadratic denominator. The test may take any value at one. -/
noncomputable def rationalTaylor (nil : IsNilpotent (p:R)) (A B D E n₂ n₃ : R) (test : R → R)
    (eqn : ∀ x : R,(p:R)∣x → test x*triangularDen D E x=n₂*x^2+n₃*x^3) :
    TriangularTaylor p A B D E n₂ (n₃-n₂*(D+E)) (triangularRatio A B D E) test := by
  let r := ratioLinear A B D E
  let u := 1+A
  let v := 1+B
  let d := D+E
  let e := D*E
  let f₃ := n₃-n₂*d
  let q := fun x => u*v-u-v-e-r*d+(-u*v-r*e)*x
  let h := fun x => -(n₂*e+f₃*d+f₃*e*x)
  refine ⟨fun x => q x*Ring.inverse (triangularDen D E x),
    fun x => h x*Ring.inverse (triangularDen D E x),?_,?_,?_,?_⟩
  · intro x hx
    have U := proper_den nil hx D E
    dsimp only [triangularRatio]
    apply U.mul_left_cancel
    rw [mul_left_comm _ (triangularNum A B x),Ring.mul_inverse_cancel _ U,mul_one]
    have I := Ring.mul_inverse_cancel _ U
    dsimp only [q,u,v,e,d,r,triangularNum,triangularDen,ratioLinear] at I ⊢
    linear_combination (norm := ring) -(x^2*((1+A)*(1+B)-(1+A)-(1+B)-D*E-
      (-1+(1+A)+(1+B)-D-E)*(D+E)+(-(1+A)*(1+B)-(-1+(1+A)+(1+B)-D-E)*(D*E))*x))*I
  · intro x hx
    have U := proper_den nil hx D E
    have I := Ring.mul_inverse_cancel _ U
    apply U.mul_left_cancel
    have T := eqn x hx
    dsimp only [h,f₃,d,e,triangularDen] at I T ⊢
    linear_combination (norm := ring) T+x^4*(n₂*(D*E)+(n₃-n₂*(D+E))*(D+E)+(n₃-n₂*(D+E))*(D*E)*x)*I
  · intro x hx
    have U := proper_den nil hx D E
    change triangularNum A B x*Ring.inverse (triangularDen D E x)*triangularDen D E x=_
    rw [Ring.inverse_mul_cancel_right _ _ U]
    dsimp only [triangularNum]; ring
  · simp [triangularRatio,triangularNum]

theorem minus_digit (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) (A B D E : R) :
    let ratio := triangularRatio A B D E
    let test := triangularMinus A B D E
    scaleSum f (a+1) ratio test-scaleSum f a ratio test =
      (p:R)^(3*a)*f (prefactorDigit hp 0)*((-2-3*ratioLinear A B D E)*((1+A)*(1+B))) := by
  intro ratio test
  let c := (1+A)*(1+B)
  have T := rationalTaylor (p:=p) ⟨_,prec⟩ A B D E c (-c) test (by
    intro x hx
    have U := proper_den (p:=p) ⟨_,prec⟩ hx D E
    dsimp only [test,triangularMinus]
    rw [Ring.inverse_mul_cancel_right _ _ U]
    dsimp only [c]; ring)
  simpa [test,triangularMinus,c] using triangular_digit f hp a prec T

theorem plus_digit (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) (A B D E : R) (ur : IsUnit (ratioLinear A B D E)) :
    let r := ratioLinear A B D E
    let w := ratioSquares A B D E
    let c := Ring.inverse r
    let f₂ := -((1+A)+(1+B))+c*((1+A)*(1+B)-(1+A)-(1+B)-D*E)
    let ratio := triangularRatio A B D E
    let test := triangularPlus A B D E
    scaleSum f (a+1) ratio test-scaleSum f a ratio test =
      (p:R)^(3*a)*f (prefactorDigit hp 0)*((-2-3*r)*f₂+(r+w)*(test 1-c)) := by
  intro r w c f₂ ratio test
  let corrected := fun x => test x+c*(ratio x-1)
  have er : c*r=1 := Ring.inverse_mul_cancel _ ur
  have stop : ratio 1=0 := by simp [ratio,triangularRatio,triangularNum]
  have T := rationalTaylor (p:=p) ⟨_,prec⟩ A B D E f₂ (-(1+A)*(1+B)*(1+c)) corrected (by
    intro x hx
    have U := proper_den (p:=p) ⟨_,prec⟩ hx D E
    have I := Ring.inverse_mul_cancel _ U
    dsimp only [r,ratioLinear] at er
    dsimp only [corrected,test,ratio,triangularPlus,triangularRatio,triangularNum,triangularDen,f₂] at I ⊢
    linear_combination (norm := ring) x*er+
      (-x*(1+x*(1+A))*(1+x*(1+B))+c*(1-x)*(1+x*(1+A))*(1+x*(1+B)))*I)
  have dig := triangular_digit f hp a prec T
  change scaleSum f (a+1) ratio corrected-scaleSum f a ratio corrected=_ at dig
  rw [show corrected=(fun x => test x+c*(ratio x-1)) from rfl,scaleSum_linear _ _ _ _ stop,
    scaleSum_linear _ _ _ _ stop] at dig
  simp only [sub_sub_sub_cancel_right] at dig
  rw [stop] at dig
  convert dig using 1
  ring

#print axioms minus_digit
#print axioms plus_digit
end AperyTowerHarmonic

