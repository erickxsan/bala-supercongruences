import Exponential
namespace TheoremB.Dilog
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Primitive A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "L" => laurentRing p
variable {R : Type*} [CommRing R]

/-- Euler derivatives of the logarithmic derivative of a single factor 1-Z^a. -/
def jet (a : ℕ) (u : R) (n : ℕ) : R := -(a:R)^(n+1)*qval n u

theorem map_jet {S : Type*} [CommRing S] (g : R →+* S) (a n : ℕ) (u : R) :
    g (jet a u n)=jet a (g u) n := by
  simp only [jet,map_mul,map_neg,map_pow,map_natCast,qval,Polynomial.hom_eval₂]
  congr 2
  ext
  simp

theorem diff_jet (d : R →+ R) (h1 : d 1=0) (hm : ∀ u v, d (u*v)=d u*v+u*d v)
    (a : ℕ) (u v : R) (hu : d u=((a:R)*v)*(u+u^2)) (n : ℕ) :
    d (jet a u n)=v*jet a u (n+1) := by
  have hn : d ((a:R)^(n+1))=0 := by
    rw [←Nat.cast_pow]
    simpa only [nsmul_one,h1,nsmul_zero] using map_nsmul d (a^(n+1)) (1:R)
  simp only [jet,hm,map_neg,hn,neg_zero,zero_mul,zero_add,diff_q d h1 hm u _ hu,pow_succ (a:R) (n+1)]
  ring

set_option maxHeartbeats 1400000 in
theorem factor_path (hp : 5≤p) (a : ℕ) (w x : L) (h : IsUnit (1-w^a)) :
    expAt hp (term hp 1 (by decide) (jet a (pole (w^a) h)) x)*(1-w^a) =
      1-(w*expAt hp x)^a := by
  let E := expR (p:=p) hp
  let u := C w*E.val
  let v := u^a
  let δ := derivative L
  have u0 : constantCoeff u=w := by simp [u,E,cc_expR]
  have h0 : constantCoeff v=w^a := by simp [v,u0]
  have hv : IsUnit (1-v) := isUnit_iff_constantCoeff.mpr (by simpa [h0] using h)
  let t := pole v hv
  have prod (A F : PowerSeries L) : δ (A*F)=δ A*F+A*δ F := by
    rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
  have dE : δ E.val=C (p:L)*E.val := deriv_expR hp
  have du : δ u=C (p:L)*u := by dsimp only [u]; rw [prod,derivative_C,dE]; ring
  have dv : δ v=((a:PowerSeries L)*C (p:L))*v := by
    cases a with
    | zero => simp [v,δ]
    | succ a =>
      dsimp only [v]; rw [derivative_pow,du,Nat.succ_sub_one,pow_succ u]; ring
  have dt := moebius_diff δ.toAddMonoidHom derivative_one prod t v _ (pole_spec ..) hv dv
  let D := jet a (pole (w^a) h)
  let F := tail hp 1 (by decide) D
  have base (n : ℕ) : constantCoeff (jet a t n)=D n := by
    have ht : constantCoeff t=pole (w^a) h := by
      apply h.mul_right_cancel
      rw [pole_spec]
      simpa only [map_mul,map_sub,map_one,h0] using congrArg constantCoeff (pole_spec v hv)
    rw [map_jet,ht]
  have dF : δ F.val=jet a t 0 := by
    have hh := moving_taylor hp (jet a t) (diff_jet δ.toAddMonoidHom derivative_one prod a t (C (p:L)) dt)
    change derivative L (tailSeries hp (0+1) (by decide) D)=_
    rw [deriv_tail]
    simpa only [base] using hh.symm
  have f0 : constantCoeff F.val=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]; exact tail_coeff_lt _ _ _ _ 0 (by decide)
  let Y := compR E F f0
  have y0 : constantCoeff Y.val=1 := (cc_subst_eq f0 _).trans (cc_expR hp)
  have dY : δ Y.val=(C (p:L)*(-(a:PowerSeries L)*t))*Y.val := by
    change derivative L (subst F.val E.val)=_
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' f0),dE,subst_mul (HasSubst.of_constantCoeff_zero' f0),subst_C,dF]
    change (C (p:L)*Y.val)*jet a t 0=_
    simp only [jet,qval_zero]; ring
  let A := Y*const (1-w^a)
  let B := 1-(const w*E)^a
  have heq : A=B := Subtype.ext (ode_unique (by
    change constantCoeff (Y.val*C (1-w^a))=constantCoeff (1-v)
    simp [h0,y0]) (by
    change δ (Y.val*C (1-w^a))=(C (p:L)*(-(a:PowerSeries L)*t))*(Y.val*C (1-w^a))
    rw [prod,dY,derivative_C]; ring) (by
    change δ (1-v)=(C (p:L)*(-(a:PowerSeries L)*t))*(1-v)
    rw [map_sub,show δ 1=0 from derivative_one,dv]
    linear_combination (C (p:L)*(a:PowerSeries L))*(pole_spec v hv)))
  simpa only [A,B,map_mul,map_sub,map_one,map_pow,const_at,Y,comp_at,E,F,D,term,expAt]
    using congrArg (atPoint x) heq

end
end TheoremB.Dilog
