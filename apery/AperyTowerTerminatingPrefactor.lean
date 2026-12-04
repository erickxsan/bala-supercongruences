import AperyTowerTerminatingSums

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyVariation AperyContiguous AperyEndpoint AperyLiftWeights AperyLiftDeformation AperyLiftTelescoping
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem properProduct_inverse (f : localRat p →+* R) (a n : ℕ) (hn : n+1=p^a)
    (J : ℕ → R) (inv : ∀ j : ℕ,(j+1:R)*J j=1) (c : R) :
    properProduct f a c=block J (((p^a:ℕ):R)*c) n := by
  rw [properProduct,←hn,prod_range_succ']
  simp only [argument,lt_self_iff_false,false_and,dite_false,map_zero,zero_mul,
    add_zero,mul_one]
  apply prod_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  have e : j+1<p^a := by omega
  have eqn := scaled_argument_inverse f a j e.le (J j) (inv j)
  have eqv : inclusiveArgument p a (j+1)=argument p a (j+1) := if_neg e.ne
  rw [eqv] at eqn
  simp only [argument,Nat.succ_pos,e,and_self,dite_true] at eqn
  rw [dif_pos ⟨Nat.succ_pos _,e⟩,eqn,hn]
  ring

private theorem pref_clear (k : ℕ) (A B D E : R) (J : ℕ → R) (inv : ∀ j : ℕ,(j+1:R)*J j=1)
    (unit : IsUnit (den (A-D) (B-E) k)) :
    pref k A B (inverseDen (A-D) (B-E))*(block J (A-D) k*block J (B-E) k)=
      (-1:R)^k*block J A k*block J B k := by
  have e := Ring.inverse_mul_cancel _ unit
  change inverseDen (A-D) (B-E) k*den (A-D) (B-E) k=1 at e
  rw [den,scaled_rising J _ _ (fun j _ => inv j),scaled_rising J _ _ (fun j _ => inv j)] at e
  rw [pref,den,scaled_rising J _ _ (fun j _ => inv j),scaled_rising J _ _ (fun j _ => inv j)]
  linear_combination (norm := ring) (-1:R)^k*block J A k*block J B k*e

/-- Exact proper and terminal prefactors at the two adjacent indices.
The odd upper index accounts for the sign in the first component of R15. -/
theorem prefactor_pair (f : localRat p →+* R) (a n : ℕ) (hn : n+1=p^a)
    (odd : Odd (n+1)) (A B D E : R) (J : ℕ → R) (inv : ∀ j : ℕ,(j+1:R)*J j=1)
    (reg : ∀ i, IsUnit (triangularDen (A-D) (B-E) (((p^a:ℕ):R)*J i)))
    (denH : IsUnit (den (((p^a:ℕ):R)*(A-D)) (((p^a:ℕ):R)*(B-E)) (n+1)))
    (denL : IsUnit (den (((p^a:ℕ):R)*(A-D)) (((p^a:ℕ):R)*(B-E)) n)) :
    let m := ((p^a:ℕ):R)
    let I := inverseDen (m*(A-D)) (m*(B-E))
    let g := (1+A)*(1+B)*Ring.inverse ((1+(A-D))*(1+(B-E)))
    pref (n+1) (m*A) (m*B) I = -g*rationalPrefactor f a A B D E ∧
      pref n (m*A) (m*B) I = rationalPrefactor f a A B D E := by
  intro m I g
  let denB := fun k => block J (m*(A-D)) k*block J (m*(B-E)) k
  let numB := fun k => block J (m*A) k*block J (m*B) k
  let U := (1+(A-D))*(1+(B-E))
  have units (k : ℕ) : IsUnit (denB k) := by
    dsimp only [denB,block]; rw [←prod_mul_distrib]
    apply prod_induction _ IsUnit (fun _ _ h h' => h.mul h') isUnit_one
    intro i _
    rw [show (1+m*(A-D)*J i)*(1+m*(B-E)*J i)=triangularDen (A-D) (B-E) (m*J i)
      by dsimp [triangularDen]; ring]
    exact reg i
  have hm : m=(n:R)+1 := by simp only [m,←hn,Nat.cast_succ]
  have one : m*J n=1 := hm ▸ inv n
  have uu := reg n
  change IsUnit (triangularDen (A-D) (B-E) (m*J n)) at uu
  rw [one] at uu
  change IsUnit ((1+1*(A-D))*(1+1*(B-E))) at uu
  simp only [one_mul] at uu
  have b (X : R) : block J (m*X) (n+1)=block J (m*X) n*(1+X) := by
    rw [block,prod_range_succ]
    change _*(1+m*X*J n)=_
    rw [show m*X*J n=m*J n*X by ring,one,one_mul]
    rfl
  have dStep : denB (n+1)=denB n*U := by dsimp only [denB,U]; rw [b,b]; ring
  have nStep : numB (n+1)=numB n*((1+A)*(1+B)) := by dsimp only [numB]; rw [b,b]; ring
  have Pc (k : ℕ) (h : IsUnit (den (m*(A-D)) (m*(B-E)) k)) :
      pref k (m*A) (m*B) I*denB k=(-1:R)^k*numB k := by
    have v := pref_clear k (m*A) (m*B) (m*D) (m*E) J inv (by simpa only [←mul_sub] using h)
    simpa only [←mul_sub,mul_assoc,I,denB,numB] using v
  have G : rationalPrefactor f a A B D E=numB n*Ring.inverse (denB n) := by
    simp only [rationalPrefactor,properProduct_inverse f a n hn J inv,numB,denB,m]
  have evenN : Even n := by obtain ⟨k,h⟩ := odd; exact ⟨k,by omega⟩
  have lo := Pc n denL
  have hi := Pc (n+1) denH
  rw [evenN.neg_one_pow,one_mul] at lo
  rw [odd.neg_one_pow,neg_one_mul,dStep,nStep] at hi
  have iv := Ring.inverse_mul_cancel _ (units n)
  have iu := Ring.inverse_mul_cancel U uu
  rw [G]
  constructor
  · apply ((units n).mul uu).mul_right_cancel
    dsimp only [g]
    change _= -(_*Ring.inverse U)*(numB n*Ring.inverse (denB n))*(denB n*U)
    linear_combination (norm := ring) hi+(1+A)*(1+B)*numB n*(Ring.inverse U*U*iv+iu)
  · exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (units n)).mpr lo

#print axioms prefactor_pair
end AperyTowerHarmonic

