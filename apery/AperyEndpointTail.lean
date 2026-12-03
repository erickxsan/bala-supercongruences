import AperyEndpointValues

namespace AperyEndpoint
open AperyVariation PowerSeries
open scoped PowerSeries

variable {F R : Type*} [Field F] [CommRing R]
variable (f : F⟦X⟧ →+* R) {p : ℕ} [Fact p.Prime] [CharP F p]

noncomputable def tailFactor (a b d e : F⟦X⟧) (j : ℕ) :=
  den a b j * (den d e (j+1))⁻¹

theorem tail_constant (a b d e : F⟦X⟧) (ha : a.constantCoeff=0) (hb : b.constantCoeff=0)
    (hd : d.constantCoeff=0) (he : e.constantCoeff=0) {j : ℕ} (hj : j+1 < p) :
    (tailFactor a b d e j).constantCoeff = ((j+1 : F)⁻¹)^2 := by
  have hfac : (j.factorial : F) ≠ 0 := fun eq =>
    (Nat.not_le.mpr (show j<p by omega))
      ((Fact.out : p.Prime).dvd_factorial.mp ((CharP.cast_eq_zero_iff F p _).mp eq))
  have hidx : (j+1 : F) ≠ 0 := by
    have hn : ((j+1 : ℕ) : F) ≠ 0 := fun eq =>
      (Nat.not_dvd_of_pos_of_lt (by omega) hj) ((CharP.cast_eq_zero_iff F p _).mp eq)
    simpa using hn
  simp only [tailFactor,den,map_mul,constantCoeff_inv,const_rising a ha,const_rising b hb,
    const_rising d hd,const_rising e he,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem tail_cancel (hp : 7 ≤ p) (a b d e : F⟦X⟧) (ha : a.constantCoeff=0) (hb : b.constantCoeff=0)
    (hd : d.constantCoeff=0) (he : e.constantCoeff=0) :
    ∃ c : F⟦X⟧, ∑ j ∈ Finset.range (p-1), tailFactor a b d e j = X*c := by
  apply X_dvd_iff.mpr
  rw [map_sum]
  have hi := congrArg (ZMod.castHom (dvd_refl p) F) (AperyResidues.inv_power_sum (p:=p) 2 (by decide) (by omega))
  simp only [map_sum,map_pow,map_inv₀,map_add,map_natCast,map_one,map_zero] at hi
  rw [← hi]
  apply Finset.sum_congr rfl
  intro j hj
  exact tail_constant a b d e ha hb hd he (by have := Finset.mem_range.mp hj; omega)

theorem h_tail (a b d e : F⟦X⟧) (j : ℕ) :
    hterm (f a) (f b) (invD f d e) (j+1) = f a*f b*f (tailFactor a b d e j) := by
  simp only [hterm,rising_head,tailFactor,den,map_mul,rising_map,map_add,map_one,invD]
  ring

theorem last_third_order (w : F) (hp : 7 ≤ p) (hs : (f X)^5=0) :
    ∃ u : R, f (Y w (p-1))-1 = (f X)^3*u := by
  let a := qa (C w) X
  let b := qb (C w) X
  let d := qd (C w) X
  let e := qe (C w) X
  have eqn := (endpoint_values f hp hs w).1
  change f (Y w (p-1)) = ∑ k ∈ Finset.range p, hterm (f a) (f b) (invD f d e) k at eqn
  conv at eqn => rhs; arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ p by omega)]
  rw [Finset.sum_range_succ'] at eqn
  simp_rw [h_tail] at eqn
  rw [← Finset.mul_sum,← map_sum] at eqn
  obtain ⟨c,hc⟩ := tail_cancel hp a b d e (by simp [a,qa]) (by simp [b,qb])
    (by simp [d,qd,qb]) (by simp [e,qe,qa])
  rw [hc,map_mul] at eqn
  refine ⟨(f (C w)-f (C w)^2)*(f (C w)^4-f (C w)^3)*f c,?_⟩
  rw [eqn]
  simp only [hterm,rising,Finset.range_zero,Finset.prod_empty,invD,den,one_mul,inv_one,map_one,
    a,b,qa,qb,map_mul,map_sub,map_pow]
  ring

theorem last_hterm (hp : 7 ≤ p) (hs : (f X)^5=0) (a b d e : F⟦X⟧)
    (ha : a.constantCoeff=0) (hb : b.constantCoeff=0) (hd : d.constantCoeff=0) (he : e.constantCoeff=0) :
    E (f a) (f b)*hterm (f a) (f b) (invD f d e) (p-1) = f a*f b := by
  have hI := den_invD f d e hd he (show p-1<p by omega)
  rw [(den_block f hp hs d e hd he).1,one_mul] at hI
  simp only [hterm,hI,mul_one]
  rw [show p-1=p-2+1 by omega,rising_head,rising_head]
  have hb' := (den_block f hp hs a b ha hb).2
  dsimp only [den] at hb'
  linear_combination (norm := ring) f a*f b*hb'

#print axioms last_third_order
end AperyEndpoint
