import Atoms
import Descent

namespace TheoremB.Dilog
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Primitive A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "LR" => laurentRing p

private def shape {A : Type*} (a : ℤ) (mul : A → A → A) (inv : A → A)
    (f₁ f₂ f₃ f₄ f₆ : A) :=
  match a with
  | 0 => mul (mul f₂ f₃) (inv f₆)
  | 1 => mul (mul f₁ f₂) (inv f₄)
  | 2 => mul (mul f₁ f₁) (inv f₃)
  | _ => mul (mul (mul f₁ f₁) f₁) (inv (mul f₂ f₂))

private theorem shape_spec {R : Type*} [CommRing R] (a : ℤ) (ha : 0≤a ∧ a≤3)
    (y : R) (u v w t h : Rˣ)
    (hu : (u:R)=1-y^1) (hv : (v:R)=1-y^2) (hw : (w:R)=1-y^3)
    (ht : (t:R)=1-y^4) (hh : (h:R)=1-y^6) :
    ((shape a (·*·) Inv.inv u v w t h:Rˣ):R)*(y^2+((a:R)-1)*y+1)=1-y := by
  have aux (N D : Rˣ) (pol : R) (e : (N:R)*pol=(1-y)*(D:R)) :
      ((N*D⁻¹:Rˣ):R)*pol=1-y := by
    apply D.isUnit.mul_right_cancel
    rw [←e,Units.val_mul,mul_right_comm _ pol, mul_assoc (N:R) _ (D:R),D.inv_mul,mul_one]
  obtain ⟨lo,hi⟩ := ha
  interval_cases a <;> apply aux <;> simp only [Units.val_mul,hu,hv,hw,ht,hh] <;> norm_num <;> ring

private def factors (a : ℤ) (P : Point p) (hp : 5≤p) : Product hp (regular P.b) P.x :=
  let h2 : IsUnit (2:ℤ_[p]) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
  let h3 : IsUnit (3:ℤ_[p]) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)
  let h4 : IsUnit (4:ℤ_[p]) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=4) (by decide) (by omega)
  let h6 : IsUnit (6:ℤ_[p]) := by
    have cop (k : ℕ) (hk : 0<k) (hlt : k<p) : k.Coprime p :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hlt)).symm
    exact unit_of_coprime 6 ((cop 2 (by decide) (by omega)).mul_left (cop 3 (by decide) (by omega)))
  shape a Product.mul Product.inv (P.atom hp 1 (by simp) (by decide))
    (P.atom hp 2 h2 (by decide)) (P.atom hp 3 h3 (by decide))
    (P.atom hp 4 h4 (by decide)) (P.atom hp 6 h6 (by decide))

private theorem shape_map {A B : Type*} (a : ℤ) (ha : 0≤a ∧ a≤3)
    (f : A → B) (m : A → A → A) (i : A → A) (M : B → B → B) (I : B → B)
    (j k l n q : A) (hm : ∀ a b, f (m a b)=M (f a) (f b)) (hi : ∀ a, f (i a)=I (f a)) :
    f (shape a m i j k l n q)=shape a M I (f j) (f k) (f l) (f n) (f q) := by
  obtain ⟨lo,hi'⟩ := ha
  interval_cases a <;> simp only [shape,hm,hi]

private theorem factors_z (a : ℤ) (ha : 0≤a ∧ a≤3) (P : Point p) (hp : 5≤p) :
    ((factors a P hp).z:LR)*((P.Z:LR)^2+((a:LR)-1)*(P.Z:LR)+1)=1-(P.Z:LR) := by
  unfold factors
  rw [shape_map a ha Product.z Product.mul Product.inv (·*·) Inv.inv _ _ _ _ _ (fun _ _ => rfl) (fun _ => rfl)]
  exact shape_spec a ha _ _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem factors_v (a : ℤ) (ha : 0≤a ∧ a≤3) (P : Point p) (hp : 5≤p) :
    ((factors a P hp).v:LR)*((P.V hp:LR)^2+((a:LR)-1)*(P.V hp:LR)+1)=1-(P.V hp:LR) := by
  unfold factors
  rw [shape_map a ha Product.v Product.mul Product.inv (·*·) Inv.inv _ _ _ _ _ (fun _ _ => rfl) (fun _ => rfl)]
  exact shape_spec a ha _ _ _ _ _ _ rfl rfl rfl rfl rfl

private theorem square_at {R : Type*} [CommRing R] (z root f s pol : R)
    (hroot : root^2=z) (hpol : IsUnit pol)
    (hbranch : s*pol=(z-1)*root) (hf : f*pol=1-z) : z*(f*f)=s^2 := by
  apply (hpol.pow 2).mul_right_cancel
  calc
    _ = root^2*(f*pol)^2 := by rw [hroot]; ring
    _ = ((z-1)*root)^2 := by rw [hf]; ring
    _ = _ := by rw [←hbranch,mul_pow]

private theorem chart_square (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p)
    (g : PS p →+* LR) (hg : ∀ k : ℤ, g (C (k:ℤ_[p]))=(k:LR))
    (f : LR) (hf : f*((g (symChart a ha hp).z)^2+((a:LR)-1)*g (symChart a ha hp).z+1)=1-g (symChart a ha hp).z) :
    g (symChart a ha hp).z*(f*f)=(g X)^2 := by
  let d := (a:ℤ_[p])-1
  let W := symRoot (p:=p) a ha hp
  let z := (W:PS p)^2
  let pol := z^2+C d*z+1
  have hd : IsUnit (d+2) := shift_unit a ha hp
  have hu : IsUnit pol := isUnit_iff_constantCoeff.mpr (by
    convert hd using 1
    simp [pol,z,W,symRoot_cc]; ring)
  have he : X*pol=(z-1)*(W:PS p) := Symmetric.branch d _ _
  have e := congrArg g he
  have ep : g pol=(g z)^2+((a:LR)-1)*g z+1 := by
    simp only [pol,d,map_add,map_pow,map_mul,map_sub,map_one,hg]
  apply square_at (g z) (g (W:PS p)) f (g X) (g pol) (map_pow ..).symm (hu.map g)
  · simpa only [map_mul,map_sub,map_one] using e
  · rw [ep]; exact hf

private theorem normalized (hp : 5≤p) (s b x : LR) (hs : rate s 1) (us : IsUnit s)
    (F : Product hp b x) (hz : (F.z:LR)=s^2) (hv : (F.v:LR)=(s^p)^2) :
    let c := scalar (half hp)
    let D := fun n => c*F.D n
    let g := c*F.g
    diff g=1-D 0*b ∧ term hp 1 (by decide) D x=g := by
  intro c D g
  have h2 : 2*c=1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg (scalar (p:=p)) (half_spec (p:=p) hp)
  have f := congrArg Units.val F.frob
  change expAt hp F.g*(F.w:LR)=(F.z:LR)^p at f
  rw [hz,pow_right_comm] at f
  have hr := rate_mul (rate_exp hp F.g) F.mid
  have hs' := rate_pow (rate_pow hs p) 2
  change diff _=_*_ at hr hs'
  rw [f] at hr
  have he := ((us.pow p).pow 2).mul_right_cancel (hr.symm.trans hs')
  constructor
  · change diff (scalar (half hp)*F.g)=_
    rw [diff_scalar_mul]
    apply cancel_nat p (Fact.out : p.Prime).ne_zero
    change (p:LR)*(c*diff F.g)=_
    dsimp only [D]
    norm_num only [Nat.cast_ofNat,mul_one] at he
    linear_combination c*he+(p:LR)*h2
  · have u : F.z^p=F.v := Units.ext (by simpa only [Units.val_pow_eq_pow_val,hz,hv,pow_right_comm s 2 p])
    have eq := F.path.trans (u.symm.trans F.frob.symm)
    have ht := expAt_injective hp (congrArg Units.val (mul_right_cancel eq))
    have lin : tail hp 1 (by decide) D=const c*tail hp 1 (by decide) F.D := by
      apply Subtype.ext; ext n : 1
      change coeff n (tailSeries hp 1 _ D)=coeff n (C c*tailSeries hp 1 _ F.D)
      rw [coeff_C_mul]
      cases n with
      | zero => rw [tail_coeff_lt _ _ _ _ _ (by decide),tail_coeff_lt _ _ _ _ _ (by decide),mul_zero]
      | succ n => rw [tail_coeff_add,tail_coeff_add]; dsimp [D]; ring
    change atPoint x (tail hp 1 _ D)=c*F.g
    rw [lin,map_mul,const_at]; exact congrArg (c*·) ht

private theorem descend_product (S : Chart p) (hp : 5≤p) (b l : PS p)
    (hb : theta S.z=b*S.z) (hA : theta l=b-expand p (Fact.out : p.Prime).ne_zero b)
    (h0 : constantCoeff l=0) (F : Product hp (regular b) (-regular l))
    (vz : (F.z:LR)=(regular (X:PS p))^2)
    (vv : (F.v:LR)=((regular (X:PS p))^p)^2) :
    ∃ B : PS p, constantCoeff B=0 ∧ theta (theta B)=b-expand p (Fact.out : p.Prime).ne_zero b ∧
      A372214.Cartier.Integrable p (A372214.Cartier.pureQ (half hp) b B) := by
  let s := regular (X:PS p)
  have rs : rate s 1 := by change euler (regular X)=_; rw [euler_regular,theta_X,one_mul]
  obtain ⟨hg,ht⟩ := normalized hp s (regular b) (-regular l) rs unit_s F vz vv
  let c := scalar (half (p:=p) hp)
  have dH : diff (c*F.H)=c*F.g*regular b := by rw [diff_scalar_mul,F.dH]; ring
  have dT : diff (c*F.T)=c*F.H*regular b := by rw [diff_scalar_mul,F.dT]; ring
  have ds (n : ℕ) : diff (c*F.D n)=(p:LR)*regular b*(c*F.D (n+1)) := by
    rw [diff_scalar_mul,F.jets]; ring
  obtain ⟨Y,V,hY,hv⟩ := primitives hp (regular l) (regular b) (c*F.g) (c*F.H) (c*F.T)
    (fun n => c*F.D n) hg dH dT ds ht
  exact descend S hp b l hb hA h0 Y V hY hv

set_option maxHeartbeats 600000 in
theorem family_pure (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) : Pure a hp := by
  let S := symChart (p:=p) a ha hp
  obtain ⟨b,A,hb,hA⟩ := sym_bounded a ha hp
  change theta S.z=b*S.z at hb
  let l := theta A
  have h0 : constantCoeff l=0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [l]
  let P : Point p := { toChart := S, b := b, ld := hb, x := -regular l }
  let f := factors a P hp
  let F := (P.variableFactor hp).mul (f.mul f)
  let s := regular (X:PS p)
  let v := (regular (p:=p)).comp (expand (R:=ℤ_[p]) p (Fact.out : p.Prime).ne_zero).toRingHom
  have hV : (P.V hp:LR)=v S.z := chart_endpoint S hp b l hb hA h0
  have castR (k : ℤ) : regular (p:=p) (C (k:ℤ_[p]))=(k:LR) := by
    change scalar (k:ℤ_[p])=(k:LR); rw [map_intCast]
  have castV (k : ℤ) : v (C (k:ℤ_[p]))=(k:LR) := by
    change regular (expand p _ (C (k:ℤ_[p])))=_; rw [expand_C,castR]
  have vz : (F.z:LR)=s^2 := by
    change (P.Z:LR)*((f.z:LR)*(f.z:LR))=s^2
    rw [Point.Z_val]
    have hf := factors_z a ha P hp
    rw [Point.Z_val] at hf
    exact chart_square a ha hp regular castR (f.z:LR) hf
  have vv : (F.v:LR)=(s^p)^2 := by
    change (P.V hp:LR)*((f.v:LR)*(f.v:LR))=_
    rw [hV]
    have hf := factors_v a ha P hp
    rw [hV] at hf
    have e := chart_square a ha hp v castV _ hf
    have vx : v X=s^p := by
      change regular (expand p _ (X:PS p))=s^p
      rw [expand_X,map_pow]
    rw [vx] at e
    exact e
  obtain ⟨B,cc,dd,hh⟩ := descend_product S hp b l hb hA h0 F vz vv
  exact pure_of_symmetric a ha hp b B hb cc dd hh

end
end TheoremB.Dilog
