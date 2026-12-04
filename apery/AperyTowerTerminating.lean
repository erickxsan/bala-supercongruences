import AperyTowerR13Vector

namespace AperyTowerHarmonic
open Finset AperyVariation AperyContiguous AperyEndpoint AperyLiftWeights
variable {R : Type*} [CommRing R]

private theorem right_units (m D E : R) (J : ℕ → R)
    (reg : ∀ i, IsUnit (triangularDen D E (m*J i))) (k : ℕ) :
    IsUnit (block J (m*D) k*block J (m*E) k) := by
  simp only [block,←prod_mul_distrib]
  apply prod_induction _ IsUnit (fun _ _ u v => u.mul v) isUnit_one
  intro i _
  rw [show (1+m*D*J i)*(1+m*E*J i)=triangularDen D E (m*J i) by dsimp [triangularDen]; ring]
  exact reg i

private theorem ratio_blocks (m A B D E : R) (J : ℕ → R)
    (reg : ∀ i, IsUnit (triangularDen D E (m*J i))) (k : ℕ) :
    (∏ i ∈ range k,triangularRatio A B D E (m*J i))*(block J (m*D) k*block J (m*E) k)=
      block J (-m) k*block J (m*(1+A)) k*block J (m*(1+B)) k := by
  simp only [block,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [show (1+m*D*J i)*(1+m*E*J i)=triangularDen D E (m*J i) by dsimp [triangularDen]; ring]
  rw [triangularRatio,Ring.inverse_mul_cancel_right _ _ (reg i)]
  dsimp only [triangularNum]; ring

/-- Both original terminating coefficients divided by the same proper
prefix, without cancellation at the terminating zero. -/
theorem factor_raw (n k : ℕ) (A B D E : R) (I J : ℕ → R)
    (inv : ∀ i : ℕ,(i+1:R)*J i=1) (m : R) (hm : m=(n:R)+1)
    (reg : ∀ i,IsUnit (triangularDen D E (m*J i)))
    (denInv : den (m*D) (m*E) (k+1)*I (k+1)=1) :
    let P :=  ∏ i ∈ range k,triangularRatio A B D E (m*J i)
    raw (n+1) (m*A) (m*B) I (k+1)=P*triangularPlus A B D E (m*J k) ∧
    raw n (m*A) (m*B) I (k+1)=P*triangularMinus A B D E (m*J k) := by
  intro P
  let q := m*J k
  let d := fun i => block J (m*D) i*block J (m*E) i
  let h := fun i => block J (-m) i*block J (m*(1+A)) i*block J (m*(1+B)) i
  have pref : P*d k=h k := ratio_blocks m A B D E J reg k
  have fac : ((k+1).factorial:R)^2*I (k+1)*d (k+1)=1 := by
    dsimp only [den] at denInv
    rw [scaled_rising J _ _ (fun i _ => inv i),scaled_rising J _ _ (fun i _ => inv i)] at denInv
    dsimp only [d]; linear_combination (norm := ring) denInv
  have step (u : R) (j : ℕ) : block J u (j+1)=block J u j*(1+u*J j) := prod_range_succ ..
  have denom : d (k+1)=d k*triangularDen D E q := by dsimp [d,triangularDen,q]; rw [step,step]; ring
  have right := right_units m D E J reg (k+1)
  change IsUnit (d (k+1)) at right
  have idx (u : R) : m+m*u=m*(1+u) := by ring
  have binom : bin R (n+1) (k+1) = -q*block J (-m) k := by
    have v := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n k)
    push_cast at v
    have lo := bin_block (R:=R) J n k (fun i _ => inv i)
    dsimp only [bin] at lo ⊢
    rw [←hm] at v lo
    rw [pow_succ]
    dsimp only [q]
    linear_combination (norm := ring) ((-1:R)^k*J k)*v-m*J k*lo+
      (-1:R)^k*((n+1).choose (k+1):R)*inv k
  have cancel := Ring.inverse_mul_cancel _ (reg k)
  constructor
  · apply right.mul_right_cancel
    rw [raw,binom]
    simp only [Nat.cast_succ,←hm,show m+1+m*A=1+m*(1+A) by ring,
      show m+1+m*B=1+m*(1+B) by ring]
    rw [scaled_rising J (m*(1+A)) _ (fun i _ => inv i),scaled_rising J (m*(1+B)) _ (fun i _ => inv i)]
    rw [step (m*(1+A)),step (m*(1+B))]
    dsimp only [triangularPlus]
    rw [show m*J k=q from rfl]
    calc
      _ = -q*h k*(1+q*(1+A))*(1+q*(1+B)) := by
        dsimp only [h,q]; linear_combination (norm := ring)
          -(m*J k*block J (-m) k*block J (m*(1+A)) k*(1+m*(1+A)*J k)*
            block J (m*(1+B)) k*(1+m*(1+B)*J k))*fac
      _ = _ := by rw [denom,←pref]; linear_combination (norm := ring) P*d k*q*(1+q*(1+A))*(1+q*(1+B))*cancel
  · have low := raw_denominator n k (m*A) (m*B) (m*D) (m*E) I J (fun i _ => inv i) denInv
    dsimp only at low
    rw [←hm,idx,idx,step (-m)] at low
    apply right.mul_right_cancel
    change raw n _ _ _ _*(block J (m*D) _*block J (m*E) _)=_
    rw [low,denom]
    dsimp only [triangularMinus]
    change _=P*(_*Ring.inverse (triangularDen D E q))*(d k*triangularDen D E q)
    have e := congrArg (fun v => v*((1+A)*(1+B)*q^2*(1-q))) pref
    dsimp only [h,q] at e cancel ⊢
    linear_combination (norm := ring) -e-
      P*d k*((1+A)*(1+B)*(m*J k)^2*(1-m*J k))*cancel

#print axioms factor_raw
end AperyTowerHarmonic

