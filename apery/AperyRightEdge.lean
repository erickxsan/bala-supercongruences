import AperyEndpointTail
import AperyObstruction
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace AperyEndpoint
open AperyVariation PowerSeries
open scoped PowerSeries

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The actual terminating deformation at the last two regular indices in characteristic p. -/
theorem right_edge (hp : 7 ≤ p) (w : F) (hw : phi w = 0) :
    3*Z w (p-1)+Z w (p-2) = 10*(w^2+w^3)+5 := by
  let J : Ideal F⟦X⟧ := Ideal.span {X^5}
  let f := Ideal.Quotient.mk J
  let a := qa (C w) X
  let b := qb (C w) X
  let d := qd (C w) X
  let e := qe (C w) X
  let I := invD f d e
  let h := hterm (f a) (f b) I
  let t := tterm (f a) (f b) I
  have hw' : phi (f (C w)) = 0 := by
    let g := f.comp (C (R:=F))
    have q := congrArg g hw
    simpa only [phi,map_add,map_pow,map_one,map_zero,RingHom.comp_apply,g] using q
  have hs : (f X)^5 = 0 := by
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have ha : a.constantCoeff = 0 := by simp [a,qa]
  have hb : b.constantCoeff = 0 := by simp [b,qb]
  have hd : d.constantCoeff = 0 := by simp [d,qd,qb]
  have he : e.constantCoeff = 0 := by simp [e,qe,qa]
  have hh (i : ℕ) (hi : i < p-1) := hterm_step (f a) (f b) (f d) (f e) I
    (den_invD f d e hd he (show i < p by omega)) (den_invD f d e hd he (show i+1 < p by omega))
  have vals := endpoint_values f hp hs w
  have h₁ := vals.1
  have h₂ := vals.2
  have thisJet := endpoint_jet (f (C w)) (f X) (f (Y w (p-1))) (f (Y w (p-2))) hw' hs
    (last_third_order f w hp hs) h t (p-1)
    (by rw [Nat.cast_sub (by omega),p_cast f (p:=p)]; norm_num)
    (by simp [h,hterm,I,invD,den,rising])
  have ma : qa (f (C w)) (f X) = f a := by simp [a,qa]
  have mb : qb (f (C w)) (f X) = f b := by simp [b,qb]
  have md : qd (f (C w)) (f X) = f d := by simp [d,qd,qb]
  have me : qe (f (C w)) (f X) = f e := by simp [e,qe,qa]
  dsimp only at thisJet
  rw [ma,mb,md,me] at thisJet
  have z := thisJet (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
    (last_hterm f hp hs a b d e ha hb hd he) (by simpa [show p-1+1=p by omega] using h₁) h₂
  have unit : IsUnit (E a b*Q a b d e) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [E,Q,ha,hb,hd,he]
  have zu : IsUnit (E (f a) (f b)*Q (f a) (f b) (f d) (f e)) := by
    simpa only [E,Q,map_mul,map_sub,map_one] using unit.map f
  have hz := zu.mul_right_inj.mp (z.trans (mul_zero _).symm)
  have q : f (3*Y w (p-1)+Y w (p-2)-jet (C w) X)=0 := by
    simpa only [jet,map_sub,map_add,map_mul,map_pow,map_ofNat] using hz
  have dv := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp q)
  have ex := (PowerSeries.X_pow_dvd_iff.mp dv) 4 (by decide)
  have js : jet (C w) (X : F⟦X⟧) =
      C (5*(w^2+w^3)-10)*X^2+C (15*(w^2+w^3))*X^3+C (10*(w^2+w^3)+5)*X^4 := by
    norm_num [jet,map_ofNat]
  rw [js] at ex
  have c3 : (3 : F⟦X⟧) = C (3 : F) := (map_ofNat _ _).symm
  rw [show (3 : F⟦X⟧)*Y w (p-1)=C (3 : F)*Y w (p-1) by rw [← c3]] at ex
  rw [map_sub] at ex
  simp only [(coeff (R:=F) 4).map_add,coeff_C_mul_X_pow,coeff_C_mul] at ex
  norm_num [Z] at ex ⊢
  linear_combination ex

/-- Closing the interior recurrence now suffices for the two original obstructions. -/
theorem obstruction_of_fourth_recurrence (hp : 7 ≤ p) (w : F) (hw : phi w = 0)
    (hrec : FourthRecurrence w p) (s : Bool) : AperyReflection.obstruction p s = 0 :=
  obstruction_of_variation hp w hw hrec (right_edge hp w hw) s

#print axioms right_edge
#print axioms obstruction_of_fourth_recurrence
end AperyEndpoint
