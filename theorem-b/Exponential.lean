import Branch
namespace TheoremB.Dilog
open PowerSeries A372214.Taylor A372214.Completion A372214.Cyclotomic A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "L" => laurentRing p

private def line (x : L) : restricted p := const x*var p
omit [Fact p.Prime] in
private theorem line_zero (x : L) : constantCoeff (line x).val=0 := by
  change constantCoeff (C x*X)=0; simp
private def Eline (hp : 5≤p) (x : L) := compR (expR hp) (line x) (line_zero x)
private theorem Eline_zero (hp : 5≤p) (x : L) : constantCoeff (Eline hp x).val=1 :=
  (cc_subst_eq (line_zero x) _).trans (cc_expR hp)
private theorem Eline_diff (hp : 5≤p) (x : L) :
    derivative L (Eline hp x).val = C ((p:L)*x)*(Eline hp x).val := by
  let h := HasSubst.of_constantCoeff_zero' (line_zero x)
  change derivative L (subst (line x).val (expR hp).val)=_
  rw [derivative_subst h,deriv_expR,subst_mul h,subst_C]
  change (C (p:L)*(Eline hp x).val)*derivative L (C x*X)=_
  rw [Derivation.leibniz,derivative_C,derivative_X,map_mul]; simp [smul_eq_mul]; ring

theorem exp_add (hp : 5≤p) (x y : L) : expAt hp (x+y)=expAt hp x*expAt hp y := by
  let F := Eline hp x*Eline hp y
  have e : Eline hp (x+y)=F := Subtype.ext (ode_unique (by
    change constantCoeff _=constantCoeff ((Eline hp x).val*(Eline hp y).val)
    rw [map_mul,Eline_zero,Eline_zero,Eline_zero,one_mul]) (Eline_diff hp _) (by
    change derivative L ((Eline hp x).val*(Eline hp y).val)=_ * ((Eline hp x).val*(Eline hp y).val)
    rw [Derivation.leibniz,Eline_diff,Eline_diff,mul_add,map_add]; simp only [smul_eq_mul]; ring))
  have at1 (z : L) : atPoint 1 (Eline hp z)=expAt hp z := by
    rw [Eline,comp_at,line,map_mul,const_at,var_at,mul_one]; rfl
  simpa only [F,map_mul,at1] using congrArg (atPoint 1) e

theorem exp_zero (hp : 5≤p) : expAt (p:=p) hp 0=1 := by
  have h := A372214.Primitive.exp_regular (p:=p) hp (0:PowerSeries ℤ_[p]) (by simp)
  have ht := HasSubst.of_constantCoeff_zero' (by simp : constantCoeff (0:PowerSeries ℤ_[p])=0)
  rw [map_zero,A372214.Primitive.expand_smallExp,←coe_substAlgHom ht] at h
  simpa only [map_add,map_mul,map_one,map_pow,substAlgHom_X,zero_pow (by decide : 2≠0),
    zero_mul,mul_zero,add_zero] using h


def eUnit (hp : 5≤p) (x : L) : Lˣ :=
  ⟨expAt hp x,expAt hp (-x),by rw [←exp_add,add_neg_cancel,exp_zero],
    by rw [←exp_add,neg_add_cancel,exp_zero]⟩

theorem eUnit_add (hp : 5≤p) (x y : L) : eUnit hp (x+y)=eUnit hp x*eUnit hp y :=
  Units.ext (exp_add hp x y)

end
end TheoremB.Dilog


