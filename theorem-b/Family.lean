import Anchors
import Two

namespace TheoremB
open PowerSeries A372214.Primitive A372214.Cartier A372214.Framing A372214.Cyclotomic A372214.B3
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def liftS (p : ℕ) [Fact p.Prime] : S →+* PS p := PowerSeries.map (Int.castRingHom ℤ_[p])
def liftU (p : ℕ) [Fact p.Prime] : Sˣ →* (PS p)ˣ := Units.map (liftS p).toMonoidHom

theorem into_lift (u : Sˣ) (F : S) :
    into (liftU p u) (liftS p F)=liftS p (into u F) := by
  simp only [into,A372214.Framing.sub_apply]
  have hx : liftS p (param u) = param (liftU p u) := by
    rw [param,param,map_mul,show liftS p X=X from map_X _]; rfl
  rw [←hx]
  exact (PowerSeries.map_subst (h:=Int.castRingHom ℤ_[p]) (HasSubst.of_constantCoeff_zero' (param_zero u)) F).symm

def zP (c : ℤ) : (PS p)ˣ := liftU p (z c)
def phiP (c : ℤ) : (PS p)ˣ := liftU p (phi c)

theorem zP_frame (c : ℤ) : zP (p:=p) c=plus*framed (phiP c) := by
  apply Units.ext
  apply into_inj (phiP c)
  change into (liftU p (phi c)) (liftS p (z c:S))=_
  rw [into_lift,show into (phi c) (z c:S)=(R c:S) from into_out _ _]
  rw [Units.val_mul,map_mul,plus_val,map_add,map_one,into_X,val_framed,into_out,
    add_mul,one_mul,param_mul]
  change liftS p (R c:S)=liftS p ((R c:S)-X)+X
  simp [liftS]

theorem phiP_cc (c : ℤ) : constantCoeff (phiP (p:=p) c:PS p)=1 := by
  change constantCoeff (PowerSeries.map _ ((R c:S)-X))=_
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]; simp

theorem zP_cc (c : ℤ) : constantCoeff (zP (p:=p) c:PS p)=1 := by
  rw [zP_frame,Units.val_mul,map_mul,plus_val,framed_cc,phiP_cc]; simp

theorem bounded_zP (c : ℤ) (hc : 0≤c ∧ c≤3) (hp : 5≤p) : Bounded (zP (p:=p) c) := by
  rw [zP_frame]
  apply bounded_mul (bounded_plus hp)
  apply bounded_framed hp _ (phiP_cc c)
  have hl : HasLD (phiP (p:=p) c) (liftS p (ld (phi c))) := by
    have ht (F : S) : theta (liftS p F)=liftS p (theta F) := by ext n; simp [liftS,coeff_theta,coeff_map]
    change theta (liftS p (phi c:S))=liftS p (ld (phi c))*liftS p (phi c:S)
    rw [ht,has_ld (phi c),map_mul]
  apply datum_of_coeff hl
  intro M hM
  have ha := minus_anchor c hc p Fact.out hp M
  simp only [K,map_sub,coeff_one, Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero hM.ne',hM.ne',if_false,zero_sub,neg_inj] at ha
  simp [liftS,coeff_map,ha]

theorem anchorP (hp : 5≤p) (c : ℤ) (hc : 0≤c ∧ c≤3) (M : ℕ) :
    coeff (p*M) (((plus*(zP (p:=p) c)⁻¹:(PS p)ˣ):PS p)^(p*M)) =
      coeff M (((plus*(zP (p:=p) c)⁻¹:(PS p)ˣ):PS p)^M) := by
  have h (j : ℕ) : coeff j (((plus*(zP (p:=p) c)⁻¹:(PS p)ˣ):PS p)^j)=
      (Int.castRingHom ℤ_[p]) (coeff j (K c)) := by
    have e := repr c j (-(j:ℤ))
    simp only [add_neg_cancel,zpow_zero,Units.val_one,mul_one] at e
    rw [←e,←coeff_map]
    change _=coeff j (liftS p _)
    have invj : liftS p ((z c ^ (-(j:ℤ)):Sˣ):S) = (↑((zP (p:=p) c)⁻¹):PS p)^j := by
      change (↑(liftU p ((z c)^(-(j:ℤ)))):PS p)=_
      rw [map_zpow,zpow_neg,zpow_natCast,←inv_pow]; rfl
    rw [map_mul (liftS p),map_pow (liftS p),map_add (liftS p),map_one,show liftS p X=X from map_X _,invj,Units.val_mul,mul_pow,plus_val]
  rw [h,h,TheoremB.minus_anchor c hc p Fact.out hp M]

end
end TheoremB

