import Analysis

-- B2PrimitiveIdentity

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Framing A372214.Taylor
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def formulaA (hp : 5≤p) (L S₂ : (laurentRing p)) := L*polyG hp-polyH hp+S₂
def formulaV (hp : 5≤p) (c : (ℤ_[p])) (L S₃ : (laurentRing p)) := polyT hp-L*polyH hp+scalar c*L^2*polyG hp-S₃

theorem primitive_derivatives (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (L S₂ S₃ d : (laurentRing p))
    (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp)
    (hg : diff (polyG hp)=1-d*regular b)
    (h₂ : diff S₂= -polyG hp*diff L+(polyG hp+L*d)*regular b)
    (h₃ : diff S₃= -S₂*diff L+(S₂-scalar c*L^2*d)*regular b) :
    diff (formulaA hp L S₂)=L ∧
    diff (formulaV hp c L S₃)=scalar c*L^2-formulaA hp L S₂*(regular b-diff L) := by
  have hc' := congrArg (scalar (p:=p)) hc
  rw [map_mul,map_ofNat,map_one] at hc'
  have hm (x y : (laurentRing p)) : diff (x*y)=diff x*y+x*diff y := euler_mul ..
  constructor
  · rw [formulaA,map_add,map_sub,hm,hg,diff_H hp b hb,h₂]; ring
  · rw [formulaV,map_sub,map_add,map_sub,hm,hm,hm,pow_two L,hm,diff_scalar,hg,diff_H hp b hb,
      diff_T hp b hb,h₃,formulaA]
    linear_combination L*polyG hp*diff L*hc'

lemma regular_inj : Function.Injective (regular (p:=p)) := by
  intro F G h
  ext n
  apply PadicInt.ext_of_toZModPow.mp
  intro e
  cases e with
  | zero =>
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim ..
  | succ e =>
    have he := congrArg (fun a : (laurentRing p) => (project e a).coeff (n:ℤ)) h
    change (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ F)).coeff (n:ℤ)=
      (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ G)).coeff (n:ℤ) at he
    simpa only [HahnSeries.ofPowerSeries_apply_coeff,coeff_map] using he

theorem identify_regular (hp : 5≤p) (A : (laurentRing p)) (L : PowerSeries (ℤ_[p]))
    (hl : PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) L=defect hp)
    (ha : diff A=regular L) (hz : constantCoeff (regularPart A.property)=0) :
    A=regular (regularPart A.property) ∧
      PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) (regularPart A.property)=canonical hp := by
  have hreg := regular_of_derivative A L ha
  refine ⟨hreg,(integral_unique ?_ ?_).symm⟩
  · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hz,map_zero]
  · have hθ : theta (regularPart A.property)=L := by
      apply regular_inj
      rw [←euler_regular,←hreg]
      exact ha
    rw [←hl,←hθ]
    ext n; simp only [coeff_theta,coeff_map,map_mul,map_natCast]

end
end A372214.Primitive

-- B2BranchUnits

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma complete_unit (x : (laurentRing p)) (h : ∀ e, IsUnit (project e x)) : IsUnit x := by
  let y (e : ℕ) := (↑(h e).unit⁻¹:LaurentAt p e)
  have hc (e : ℕ) : project e x*y e=1 := (h e).unit.mul_inv
  have hy : LaurentCompatible y := by
    intro e E he k
    let r := mapL (reduce p e E he)
    have eq : r (y E)=y e := by
      apply (h e).mul_left_cancel
      have h' := congrArg r (hc E)
      rw [map_mul,map_one,project_reduce] at h'
      exact h'.trans (hc e).symm
    exact congrArg (fun a : LaurentAt p e => a.coeff k) eq
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,hy⟩,extL (fun e => hc e)⟩

def Z (hp : 5≤p) := regular (branchZ hp)
def Vz (hp : 5≤p) := regular (expand p (Fact.out : p.Prime).ne_zero (branchZ hp))
def s (p : ℕ) [Fact p.Prime] := regular (X:PowerSeries ℤ_[p])

lemma unit_Z (hp : 5≤p) : IsUnit (Z hp) := by
  apply IsUnit.map regular
  apply isUnit_iff_constantCoeff.mpr
  rw [show constantCoeff (branchZ hp)=1 from Symmetric.cc_z _ _]; exact isUnit_one

lemma unit_s : IsUnit (s p) := by
  apply complete_unit; intro e
  change IsUnit (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ X))
  rw [PowerSeries.map_X]; exact local_unit _ constantCoeff_X (by simp)

lemma unit_denZ (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (m : ℕ) :
    IsUnit (1-(Z hp^a)^(p^m)) := by
  apply complete_unit; intro e
  simp only [map_sub,map_one,map_pow]
  exact branch_den_unit hp a ha hap e m

lemma branch_square (hp : 5≤p) :
    s p^2*(1-Z hp^3)^2=Z hp*(1-Z hp)^4 := by
  let z := branchZ hp
  let w := Symmetric.w (R:=(ℤ_[p])) (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
    (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))
  have h : X*(z^2+z+1)=(z-1)*w := Symmetric.branch _ _
  have hh : X*(1-z^3)= -(z-1)^2*w := by linear_combination (1-z)*h
  have sq : X^2*(1-z^3)^2=z*(1-z)^4 := by
    have he := congrArg (fun a : PowerSeries (ℤ_[p]) => a^2) hh
    change X^2*(1-z^3)^2=w^2*(1-z)^4
    linear_combination he
  simpa only [s,Z,map_mul,map_pow,map_sub,map_one] using congrArg regular sq

lemma expanded_square (hp : 5≤p) :
    (s p^p)^2*(1-Vz hp^3)^2=Vz hp*(1-Vz hp)^4 := by
  have he := branch_square hp
  have h : (X:PowerSeries (ℤ_[p]))^2*(1-branchZ hp^3)^2=branchZ hp*(1-branchZ hp)^4 := by
    apply regular_inj
    simpa only [s,Z,map_mul,map_pow,map_sub,map_one] using he
  have hx := congrArg (expand p (Fact.out : p.Prime).ne_zero) h
  simp only [map_mul,map_pow,map_sub,map_one,expand_X] at hx
  exact (show _ from by simpa only [Vz,s,map_mul,map_pow,map_sub,map_one] using congrArg regular hx)


lemma unit_denV (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) : IsUnit (1-Vz hp^a) := by
  let z := branchZ hp
  have cc : constantCoeff z=1 := Symmetric.cc_z _ _
  have lin : coeff 1 z=3 := Symmetric.linear_z _ _
  have hl : IsUnit (coeff 1 (1-z^a)) := by
    simpa [coeff_one_pow_at_one z cc,lin] using
      ((padic_unit_of_lt ha hap).mul (show IsUnit (3:(ℤ_[p])) by
        exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))).neg
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr (show constantCoeff (1-z^a)=0 by simp [cc])
  have hunit : IsUnit U := isUnit_iff_constantCoeff.mpr (by simpa [hU,coeff_one_mul] using hl)
  let h := (regular (p:=p)).comp (expand p (Fact.out : p.Prime).ne_zero).toRingHom
  have he := congrArg h hU
  simp only [map_sub,map_one,map_pow,map_mul] at he
  change IsUnit (1-(h z)^a)
  rw [he]
  have hx : IsUnit (h X) := by
    change IsUnit (regular (expand p _ X)); rw [expand_X,map_pow]; exact (unit_s (p:=p)).pow _
  exact hx.mul (hunit.map h)

end
end A372214.Primitive

-- B2Involution

namespace A372214.Completion
open A372214.Cyclotomic HahnSeries PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

def twist (F : LaurentSeries R) : LaurentSeries R where
  coeff n := (n.negOnePow:R)*F.coeff n
  isPWO_support' := F.isPWO_support.mono fun n hn hz => hn (by simp [hz])

lemma twist_coeff (F : LaurentSeries R) (n : ℤ) :
    (twist F).coeff n=(n.negOnePow:R)*F.coeff n := rfl

lemma twist_support (F : LaurentSeries R) : (twist F).support ⊆ F.support :=
  fun n hn hz => hn (by simp [twist_coeff,hz])

def reflL : LaurentSeries R →+* LaurentSeries R where
  toFun := twist
  map_zero' := by ext n; simp [twist_coeff]
  map_one' := by
    ext n
    rw [twist_coeff,HahnSeries.coeff_one]
    split_ifs with h
    · subst n; simp
    · simp
  map_add' F G := by ext n; simp [twist_coeff,mul_add]
  map_mul' F G := by
    ext k
    have hs (A : LaurentSeries R) : (twist A).support=A.support := by
      apply Set.Subset.antisymm (twist_support A)
      intro n hn hz
      change (n.negOnePow:R)*A.coeff n=0 at hz
      apply hn
      apply (n.negOnePow.isUnit.map (Int.castRingHom R)).mul_left_cancel
      rw [mul_zero]; exact hz
    simp only [twist_coeff,HahnSeries.coeff_mul,hs,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    have he := (Finset.mem_antidiagonal.mp hij).2.2
    rw [←he,Int.negOnePow_add,Units.val_mul,Int.cast_mul] <;> try rw [twist_coeff,twist_coeff]
    ring

def reflect {p : ℕ} : laurentRing p →+* laurentRing p where
  toFun F := ⟨fun e => reflL (project e F),by
    intro e E h k
    change reduce p e E h ((k.negOnePow:Res p E)*(F.val E).coeff k)=(k.negOnePow:Res p e)*(F.val e).coeff k
    rw [map_mul,map_intCast,F.property]⟩
  map_zero' := extL fun _ => reflL.map_zero
  map_one' := extL fun _ => reflL.map_one
  map_add' F G := extL fun _ => reflL.map_add _ _
  map_mul' F G := extL fun _ => reflL.map_mul _ _

lemma reflect_regular {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p]) :
    reflect (regular F)=regular (rescale (-1) F) := by
  apply extL; intro e; ext k
  change (k.negOnePow:Res p e)*(place e F).coeff k=(place e (rescale (-1) F)).coeff k
  by_cases hk : k<0
  · simp only [place,RingHom.comp_apply,neg_coeff_regular _ hk,mul_zero]
  · lift k to ℕ using (by omega) with n
    simp [place,HahnSeries.ofPowerSeries_apply_coeff]
    
lemma reflect_scalar {p : ℕ} [Fact p.Prime] (c : ℤ_[p]) : reflect (scalar c)=scalar c := by
  change reflect (regular (PowerSeries.C c))=_
  rw [reflect_regular]; apply congrArg regular
  ext n; cases n <;> simp [PowerSeries.coeff_C]

lemma odd_constant_zero {p : ℕ} [Fact p.Prime] (F : laurentRing p)
    (h : reflect F= -F) : constantCoeff (regularPart F.property)=0 := by
  have eq (a b : laurentRing p) (hb : ∀ e, (project e a).coeff 0= -(project e b).coeff 0) :
      coeffLimit (scalarAt a.property 0)= -coeffLimit (scalarAt b.property 0) := by
    apply PadicInt.ext_of_toZModPow.mp; intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    | succ e => rw [map_neg,coeffLift,coeffLift]; exact hb e
  have he : ∀ e, (project e F).coeff 0= -(project e F).coeff 0 := by
    intro e
    have hh := congrArg (fun a : laurentRing p => (project e a).coeff 0) h
    change ((0:ℤ).negOnePow:Res p e)*(project e F).coeff 0=((-project e F).coeff 0) at hh
    simpa using hh
  have hh := eq F F he
  change coeffLimit (scalarAt F.property (0:ℤ))=0
  apply mul_left_cancel₀ (by norm_num : (2:ℤ_[p])≠0)
  linear_combination hh

lemma reflect_at_odd {p : ℕ} (F : restricted p) (x : laurentRing p) (hx : reflect x= -x)
    (hF : ∀ n, reflect (PowerSeries.coeff n F.val)= -((-1:laurentRing p)^n)*PowerSeries.coeff n F.val) :
    reflect (atPoint x F)= -atPoint x F := by
  apply extL; intro e
  let H := pol e F
  let t := project e x
  have h (n : ℕ) : reflL (H.coeff n)= -((-1:LaurentAt p e)^n)*H.coeff n := by
    have hh := congrArg (project e) (hF n)
    rw [map_mul,map_neg,map_pow,map_neg,map_one] at hh
    rw [show project e (reflect (PowerSeries.coeff n F.val))=reflL (project e (PowerSeries.coeff n F.val)) from rfl] at hh
    simpa only [H,pol_coeff] using hh
  have ht : reflL t= -t := (congrArg (project e) hx).trans (map_neg ..)
  change reflL (H.eval t)= -(H.eval t)
  rw [Polynomial.eval_eq_sum_range,map_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro n _
  rw [map_mul,map_pow,h,ht,neg_eq_neg_one_mul t,mul_pow]
  have hsign : (-1:LaurentAt p e)^n*(-1)^n=1 := by rw [←mul_pow]; simp
  linear_combination -(H.coeff n*t^n)*hsign

end
end A372214.Completion

-- B2Symmetry

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rootUnit (hp : 5≤p) : (PowerSeries (ℤ_[p]))ˣ :=
  (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (Symmetric.w
      (R:=(ℤ_[p])) (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
      (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)))) by
    rw [Symmetric.cc_w]; exact isUnit_one)).unit

lemma root_cc (hp : 5≤p) : constantCoeff (rootUnit hp:(PowerSeries (ℤ_[p])))=1 := Symmetric.cc_w _ _
lemma root_sq (hp : 5≤p) : (rootUnit hp:(PowerSeries (ℤ_[p])))^2=branchZ hp := rfl

lemma root_symmetry (hp : 5≤p) : (rescale (-1) (rootUnit hp:(PowerSeries (ℤ_[p]))))*(rootUnit hp:(PowerSeries (ℤ_[p])))=1 := by
  let a : (PowerSeries (ℤ_[p])) := rootUnit hp
  let b := rescale (-1) a
  have h : X*(a^4+a^2+1)=(a^2-1)*a := by
    have hh : X*((a^2)^2+a^2+1)=(a^2-1)*a := Symmetric.branch _ _
    simpa only [←pow_mul] using hh
  have hr := congrArg (rescale (-1:(ℤ_[p]))) h
  simp only [map_mul,map_pow,map_add,map_sub,map_one,rescale_neg_one_X] at hr
  change -X*(b^4+b^2+1)=(b^2-1)*b at hr
  let Q := a^3*b^2-a^3+a^2*b^3+2*a^2*b+2*a*b^2+a-b^3+b
  have hq : (b*a-1)*Q=0 := by
    dsimp [Q]
    linear_combination -(b^4+b^2+1)*h-(a^4+a^2+1)*hr
  have ha : constantCoeff a=1 := root_cc hp
  have hb : constantCoeff b=1 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,ha]
  have h6 : IsUnit (6:(ℤ_[p])) := by
    have h2 := padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
    have h3 := padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)
    convert h2.mul h3 using 1; norm_num
  have hu : IsUnit Q := isUnit_iff_constantCoeff.mpr (by
    simpa only [Q,map_add,map_sub,map_pow,map_mul,map_ofNat,ha,hb,one_pow,mul_one,one_mul,
      show (1:(ℤ_[p]))-1+1+2+2+1-1+1=6 by ring] using h6)
  apply sub_eq_zero.mp
  exact hu.mul_right_cancel (hq.trans (zero_mul Q).symm)

lemma z_symmetry (hp : 5≤p) : rescale (-1) (branchZ hp)*branchZ hp=1 := by
  rw [←root_sq,map_pow,←mul_pow,root_symmetry,one_pow]

lemma rescale_theta (F : (PowerSeries (ℤ_[p]))) : rescale (-1) (theta F)=theta (rescale (-1) F) := by
  ext n; simp; ring

lemma rescale_expand (hp : 5≤p) (F : (PowerSeries (ℤ_[p]))) :
    rescale (-1) (expand p (Fact.out : p.Prime).ne_zero F)=
      expand p (Fact.out : p.Prime).ne_zero (rescale (-1) F) := by
  ext n
  rw [coeff_rescale,coeff_expand,coeff_expand]
  by_cases h : p∣n
  · obtain ⟨k,rfl⟩ := h
    rw [if_pos (dvd_mul_right p k),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos,coeff_rescale,pow_mul,
      ((Fact.out : p.Prime).odd_of_ne_two (by omega)).neg_one_pow,if_pos (dvd_mul_right p k)]
  · simp [h]

lemma input_antipodal (hp : 5≤p) (b : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp) :
    rescale (-1) b+b=0 := by
  let r := rescale (-1:(ℤ_[p]))
  let z := branchZ hp
  have he := congrArg theta (z_symmetry hp)
  rw [theta_mul,←rescale_theta,hb,map_mul,theta_one] at he
  have hprod : r z*z=1 := z_symmetry hp
  have oddb : r b+b=0 := by
    change r b*r z*z+r z*(b*z)=0 at he
    rw [show r b*r z*z+r z*(b*z)=(r b+b)*(r z*z) by ring,hprod,mul_one] at he
    exact he
  exact oddb

lemma defect_odd (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (h0 : constantCoeff L=0) :
    rescale (-1) L= -L := by
  let r := rescale (-1:(ℤ_[p]))
  have oddb : r b+b=0 := input_antipodal hp b hb
  have hh : theta (r L+L)=0 := by
    rw [theta_add,←rescale_theta,hL,map_sub,rescale_expand hp]
    have eq := congrArg (expand p (Fact.out : p.Prime).ne_zero) oddb
    rw [map_add,map_zero] at eq
    linear_combination oddb-eq
  have cc : constantCoeff (r L+L)=0 := by
    rw [map_add,←coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,h0,add_zero]
  have he := theta_eq_zero hh
  rw [cc,map_zero] at he
  exact eq_neg_of_add_eq_zero_left he

end
end A372214.Primitive

-- B2Reversal

namespace A372214.Cyclotomic
open Polynomial Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma weight_reverse (e j k : ℕ) (h : k≤p^(e+1)) :
    weight p e j (p^(e+1)-k)=(-1:Res p e)^j*weight p e j k := by
  let N := p^(e+1)
  have hd : p∣N := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hmod : (N:Res p e)=0 := ZMod.natCast_self _
  have hdiv : p∣N-k ↔ p∣k := Nat.dvd_sub_iff_right h hd
  change weight p e j (N-k)=_
  unfold weight
  simp only [hdiv]
  split_ifs with hk
  · simp
  let u := unitIndex (Fact.out : p.Prime) e k hk
  have hu : (u:Res p e)=k := ZMod.coe_unitOfCoprime ..
  rw [Nat.cast_sub h,hmod,zero_sub,←hu,show -(u:Res p e)=((-u):(Res p e)ˣ) from rfl,ZMod.inv_coe_unit,ZMod.inv_coe_unit]
  rw [inv_neg,Units.val_neg,neg_eq_neg_one_mul,mul_pow]

lemma evaluate_reverse {R : Type*} [CommRing R] (e j : ℕ) (c : Res p e →+* R)
    (z : Rˣ) (h : IsUnit (1-(z:R)^(p^(e+1)))) (hi : IsUnit (1-(↑z⁻¹:R)^(p^(e+1)))) :
    evaluate p e j c (↑z⁻¹:R) hi=(-1:R)^(j+1)*evaluate p e j c (z:R) h := by
  let N := p^(e+1)
  let f := numerator p e j
  have hsum (w : R) : f.eval₂ c w=∑ k ∈ range (N+1),c (weight p e j k)*w^k := by
    have hh := PowerSeries.eval₂_trunc_eq_sum_range w c N (P p e j)
    rw [sum_range_succ]
    have hN : p∣N := dvd_pow_self _ (Nat.succ_ne_zero _)
    simp only [weight,hN,if_true,map_zero,zero_mul,add_zero]
    simpa only [f,numerator,N,P,PowerSeries.coeff_mk,weight] using hh
  have hpow (k : ℕ) (hk : k≤N) : (↑z⁻¹:R)^k*(z:R)^N=(z:R)^(N-k) := by
    nth_rw 1 [show N=k+(N-k) by omega]
    rw [pow_add,←mul_assoc,←mul_pow,z.inv_mul,one_pow,one_mul]
  have rev : f.eval₂ c (↑z⁻¹:R)*(z:R)^N=(-1:R)^j*f.eval₂ c (z:R) := by
    rw [hsum,hsum,sum_mul,mul_sum,←sum_range_reflect (fun k => (-1:R)^j*(c (weight p e j k)*(z:R)^k)) (N+1)]
    apply sum_congr rfl
    intro k hk
    have hk' : k≤N := by simpa only [mem_range,Nat.lt_succ_iff] using hk
    rw [Nat.add_sub_cancel,mul_assoc,hpow _ hk',weight_reverse e j k hk',map_mul,map_pow,map_neg,map_one]
    have hsign : (-1:R)^j*(-1)^j=1 := by rw [←mul_pow]; simp
    linear_combination -(c (weight p e j k)*(z:R)^(N-k))*hsign
  have hE := eval_mul_den p e j c (z:R) h
  have hI := eval_mul_den p e j c (↑z⁻¹:R) hi
  change evaluate _ _ _ _ _ _*(1-(z:R)^N)=f.eval₂ c (z:R) at hE
  change evaluate _ _ _ _ _ _*(1-(↑z⁻¹:R)^N)=f.eval₂ c (↑z⁻¹:R) at hI
  have hinv : (↑z⁻¹:R)^N*(z:R)^N=1 := by rw [←mul_pow,z.inv_mul,one_pow]
  apply h.mul_right_cancel
  rw [pow_succ]
  linear_combination -(z:R)^N*hI + (-1:R)^j*hE - rev - evaluate p e j c (↑z⁻¹:R) hi*hinv

end
end A372214.Cyclotomic

-- B2LogDerivatives

namespace A372214.Taylor
open Polynomial A372214.Completion
noncomputable section
variable {R : Type*} [CommRing R]

def qpoly : ℕ → Polynomial ℤ
  | 0 => X
  | n+1 => (X+X^2)*(qpoly n).derivative

def qval (n : ℕ) (x : R) : R := (qpoly n).eval₂ (Int.castRingHom R) x

lemma qval_zero (x : R) : qval 0 x=x := Polynomial.eval₂_X ..

lemma diff_q (d : R →+ R) (h1 : d 1=0) (hm : ∀ a b, d (a*b)=d a*b+a*d b)
    (x v : R) (hx : d x=v*(x+x^2)) (n : ℕ) : d (qval n x)=v*qval (n+1) x := by
  let h := Int.castRingHom R
  let P := (qpoly n).map h
  have hz : coefficientDiff d P=0 := by
    ext i
    rw [coefficientDiff_coeff,Polynomial.coeff_zero,Polynomial.coeff_map]
    change d ((qpoly n).coeff i:R)=0
    simpa only [zsmul_one,h1,zsmul_zero] using map_zsmul d ((qpoly n).coeff i) (1:R)
  have he := chain_poly d h1 hm P x
  rw [hz,Polynomial.eval_zero,zero_add,hx,show P.derivative=(qpoly n).derivative.map h from Polynomial.derivative_map ..] at he
  simp only [P,Polynomial.eval_map] at he
  change d ((qpoly n).eval₂ h x)=v*(((X+X^2)*(qpoly n).derivative).eval₂ h x)
  rw [he]; simp only [eval₂_mul,eval₂_add,eval₂_pow,eval₂_X]; ring

def logD (c x y : R) (n : ℕ) : R :=
  (if n=0 then c else 0)-2*qval n x+3^(n+1)*qval n y

lemma diff_logD (d : R →+ R) (h1 : d 1=0) (hm : ∀ a b, d (a*b)=d a*b+a*d b)
    (v c x y : R) (hc : d c=0) (hx : d x=v*(x+x^2))
    (hy : d y=(3*v)*(y+y^2)) (n : ℕ) :
    d (logD c x y n)=v*logD c x y (n+1) := by
  have hcast (k : ℕ) : d (k:R)=0 := by
    simpa only [nsmul_one,h1,nsmul_zero] using map_nsmul d k (1:R)
  have hconst : d (if n=0 then c else 0)=0 := by split_ifs <;> simp [hc]
  have h2 : d (2:R)=0 := hcast 2
  have h3 : d ((3:R)^(n+1))=0 := by exact_mod_cast hcast (3^(n+1))
  unfold logD
  rw [map_add,map_sub,hm,hm,hconst,h2,h3,diff_q d h1 hm x v hx,diff_q d h1 hm y (3*v) hy]
  simp only [Nat.add_one_ne_zero,if_false,pow_succ _ (n+1)]; ring

lemma moebius_diff (d : R →+ R) (h1 : d 1=0) (hm : ∀ a b, d (a*b)=d a*b+a*d b)
    (x u v : R) (h : x*(1-u)=u) (hu : IsUnit (1-u)) (hv : d u=v*u) :
    d x=v*(x+x^2) := by
  have he := congrArg d h
  rw [hm,map_sub,h1,hv] at he
  apply hu.mul_right_cancel
  linear_combination he-v*(x+1)*h

end
end A372214.Taylor

-- B2PathODE

namespace A372214.Taylor
open A372214.Completion A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma cancel_nat (n : ℕ) (hn : n≠0) {x y : (laurentRing p)} (h : (n:(laurentRing p))*x=(n:(laurentRing p))*y) : x=y := by
  apply sub_eq_zero.mp
  apply int_torsion (n:ℤ) (Int.natCast_ne_zero.mpr hn)
  rw [Int.cast_natCast,mul_sub,h,sub_self]

lemma ode_unique {F G L : PowerSeries (laurentRing p)} (h0 : constantCoeff F=constantCoeff G)
    (hf : derivative (laurentRing p) F=L*F) (hg : derivative (laurentRing p) G=L*G) : F=G := by
  ext k : 1
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      apply cancel_nat (n+1) (by omega)
      have eq : coeff n (L*F)=coeff n (L*G) := by
        rw [coeff_mul,coeff_mul]
        refine Finset.sum_congr rfl (fun ij hij => ?_)
        rw [ih ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]
      rw [←hf,←hg,coeff_derivative,coeff_derivative] at eq
      push_cast
      linear_combination eq

lemma tail_zero_deriv (hp : 5≤p) (D : ℕ → (laurentRing p)) :
    derivative (laurentRing p) (tailSeries hp 0 (by decide) D)=C (p:(laurentRing p))*tailSeries hp 0 (by decide) (fun i => D (i+1)) := by
  have h := congrArg (derivative (laurentRing p)) (tail_raise hp 0 (by decide) D)
  simp only [pow_zero,mul_one,map_sub,derivative_C,sub_zero,Derivation.leibniz,smul_eq_mul,mul_zero,add_zero,
    deriv_tail] at h
  exact h.symm

theorem moving_taylor (hp : 5≤p) (F : ℕ → PowerSeries (laurentRing p))
    (h : ∀ n, derivative (laurentRing p) (F n)=C (p:(laurentRing p))*F (n+1)) :
    F 0=tailSeries hp 0 (by decide) (fun n => constantCoeff (F n)) := by
  let D := fun n => constantCoeff (F n)
  let T := fun n => tailSeries hp 0 (by decide) (fun i => D (n+i))
  have deriv (n : ℕ) : derivative (laurentRing p) (T n)=C (p:(laurentRing p))*T (n+1) := by
    dsimp only [T]; rw [tail_zero_deriv]; simp only [Nat.add_right_comm n 1,Nat.add_assoc]
  have eq : ∀ k n : ℕ, coeff k (F n)=coeff k (T n) := by
    intro k
    induction k with
    | zero =>
      intro n
      have z : divided hp 0 (by decide) 0=1 := by simpa using divided_spec hp 0 (by decide) 0
      simp only [T,tailSeries,pow_zero,one_mul,coeff_mk,z,map_one,Nat.add_zero,D,coeff_zero_eq_constantCoeff_apply]
    | succ k ih =>
      intro n
      apply cancel_nat (k+1) (by omega)
      have he := congrArg (coeff k) (h n)
      have hd := congrArg (coeff k) (deriv n)
      rw [coeff_derivative,coeff_C_mul,ih] at he
      rw [coeff_derivative,coeff_C_mul] at hd
      push_cast
      linear_combination he-hd
  ext k : 1
  simpa only [T,D,Nat.zero_add] using eq k 0

end
end A372214.Taylor

-- B2Path

namespace A372214.Taylor
open A372214.Cyclotomic A372214.Completion A372214.Primitive PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pole {R : Type*} [CommRing R] (w : R) (h : IsUnit (1-w)) := w*(↑h.unit⁻¹:R)
lemma pole_spec {R : Type*} [CommRing R] (w : R) (h : IsUnit (1-w)) : pole w h*(1-w)=w := by
  change (w*↑h.unit⁻¹)*(h.unit:R)=w
  rw [mul_assoc,h.unit.inv_mul,mul_one]

lemma map_pole {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (w : R) (h : IsUnit (1-w)) (h' : IsUnit (1-g w)) :
    g (pole w h)=pole (g w) h' := by
  apply h'.mul_right_cancel
  rw [pole_spec,←map_one g,←map_sub,←map_mul,pole_spec]

lemma map_logD {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (c x y : R) (n : ℕ) : g (logD c x y n)=logD (g c) (g x) (g y) n := by
  have q (z : R) : g (qval n z)=qval n (g z) := by
    unfold qval; rw [Polynomial.hom_eval₂]; congr 1; ext; simp
  simp only [logD,map_add,map_sub,map_mul,map_pow,map_ofNat,q,apply_ite g,map_zero]

lemma deriv_expR (hp : 5≤p) : derivative (laurentRing p) (expR hp).val=C (p:(laurentRing p))*(expR hp).val :=
  tail_zero_deriv hp _

lemma cc_expR (hp : 5≤p) : constantCoeff (expR hp).val=1 := by
  rw [expR_series,←coeff_zero_eq_constantCoeff_apply,coeff_map]
  simp [smallExp,expCoeff]

set_option maxHeartbeats 1000000 in
theorem path_identity (hp : 5≤p) (c w : (laurentRing p)) (hc : 2*c=1)
    (h : IsUnit (1-w)) (h3 : IsUnit (1-w^3)) (x : (laurentRing p)) :
    let D := logD c (pole w h) (pole (w^3) h3)
    let t := atPoint x (tail hp 1 (by decide) D)
    let v := w*expAt hp x
    expAt hp t^2*(1-v^3)^2*(1-w)^4=expAt hp x*(1-v)^4*(1-w^3)^2 := by
  let E := expR (p:=p) hp
  let u := C w*E.val
  have u0 : constantCoeff u=w := by simp [u,E,cc_expR]
  have hu : IsUnit (1-u) := isUnit_iff_constantCoeff.mpr (by simpa [u0] using h)
  have hu3 : IsUnit (1-u^3) := isUnit_iff_constantCoeff.mpr (by simpa [u0] using h3)
  let a := pole u hu
  let b := pole (u^3) hu3
  let δ := derivative (laurentRing p)
  have prod (A F : (PowerSeries (laurentRing p))) : δ (A*F)=δ A*F+A*δ F := by rw [Derivation.leibniz]; simp [smul_eq_mul]; ring
  have d1 : δ 1=0 := derivative_one
  have dE : δ E.val=C (p:(laurentRing p))*E.val := deriv_expR hp
  have du : δ u=C (p:(laurentRing p))*u := by dsimp only [u]; rw [prod,derivative_C,dE]; ring
  have du3 : δ (u^3)=(3*C (p:(laurentRing p)))*u^3 := by rw [derivative_pow,du]; norm_num; ring
  have da : δ a=C (p:(laurentRing p))*(a+a^2) :=
    moebius_diff δ.toAddMonoidHom d1 prod _ _ _ (pole_spec u hu) hu du
  have db : δ b=(3*C (p:(laurentRing p)))*(b+b^2) :=
    moebius_diff δ.toAddMonoidHom d1 prod _ _ _ (pole_spec (u^3) hu3) hu3 du3
  let D := logD c (pole w h) (pole (w^3) h3)
  let F := tail hp 1 (by decide) D
  have base (n : ℕ) : constantCoeff (logD (C c) a b n)=D n := by
    rw [map_logD,constantCoeff_C]
    have ha : constantCoeff a=pole w h := (map_pole constantCoeff u hu (by simpa [u0] using h)).trans (by simp [u0])
    have hb : constantCoeff b=pole (w^3) h3 := (map_pole constantCoeff (u^3) hu3 (by simpa [u0] using h3)).trans (by simp [u0])
    rw [ha,hb]
  have dF : δ F.val=logD (C c) a b 0 := by
    have hh := moving_taylor hp (logD (C c) a b)
      (diff_logD δ.toAddMonoidHom d1 prod _ _ a b derivative_C da db)
    change derivative (laurentRing p) (tailSeries hp (0+1) (by decide) D)=_
    rw [deriv_tail hp 0 (by decide) D]
    simpa only [base] using hh.symm
  have f0 : constantCoeff F.val=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply]; exact tail_coeff_lt _ _ _ _ 0 (by decide)
  let Y := compR E F f0
  have y0 : constantCoeff Y.val=1 := (Framing.cc_subst_eq f0 _).trans (cc_expR hp)
  have dY : δ Y.val=C (p:(laurentRing p))*(C c-2*a+3*b)*Y.val := by
    change derivative (laurentRing p) (subst F.val E.val)=_
    rw [derivative_subst (HasSubst.of_constantCoeff_zero' f0),dE,subst_mul (HasSubst.of_constantCoeff_zero' f0),subst_C,dF]
    change (C (p:(laurentRing p))*Y.val)*logD (C c) a b 0=_
    simp [logD,qval_zero]; ring
  let U := const w*E
  let left := Y^2*(1-U^3)^2*(1-const w)^4
  let right := E*(1-U)^4*(1-(const w)^3)^2
  have hcc : 2*C c=(1:(PowerSeries (laurentRing p))) := by simpa only [map_mul,map_ofNat,map_one] using congrArg C hc
  have hleft : δ left.val=(C (p:(laurentRing p))*(1-4*a))*left.val := by
    change δ (Y.val^2*(1-u^3)^2*(1-C w)^4)=C (p:(laurentRing p))*(1-4*a)*(Y.val^2*(1-u^3)^2*(1-C w)^4)
    rw [prod,prod,derivative_pow,derivative_pow,derivative_pow,map_sub,map_sub,derivative_C,d1,du3,dY]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat]
    have hb : b*(1-u^3)=u^3 := pole_spec (u^3) hu3 
    linear_combination C (p:(laurentRing p))*Y.val^2*(1-u^3)^2*(1-C w)^4*hcc +
      6*C (p:(laurentRing p))*Y.val^2*(1-u^3)*(1-C w)^4*hb
  have hright : δ right.val=(C (p:(laurentRing p))*(1-4*a))*right.val := by
    change δ (E.val*(1-u)^4*(1-(C w)^3)^2)=C (p:(laurentRing p))*(1-4*a)*(E.val*(1-u)^4*(1-(C w)^3)^2)
    rw [prod,prod,derivative_pow,derivative_pow,map_sub,map_sub,derivative_pow,derivative_C,d1,du,dE]
    norm_num only [Nat.reduceSub,Nat.cast_ofNat]
    have ha : a*(1-u)=u := pole_spec u hu
    linear_combination 4*C (p:(laurentRing p))*E.val*(1-u)^3*(1-(C w)^3)^2*ha
  have eq : left=right := Subtype.ext (ode_unique (by
    change constantCoeff (Y.val^2*(1-u^3)^2*(1-C w)^4)=constantCoeff (E.val*(1-u)^4*(1-(C w)^3)^2)
    simp [y0,u0,E,cc_expR]; ring) hleft hright)
  have he := congrArg (atPoint x) eq
  simpa only [left,right,U,Y,E,F,D,expAt,map_mul,map_pow,map_sub,map_one,const_at,comp_at] using he

end
end A372214.Taylor

-- B2TailDifferential

namespace A372214.Taylor
open A372214.Completion A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def term (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) (x : (laurentRing p)) := atPoint x (tail hp d hd D)

lemma term_diff (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (D : ℕ → (laurentRing p)) (x b : (laurentRing p))
    (hD : ∀ n, diff (D n)=(p:(laurentRing p))*b*D (n+1)) :
    diff (term hp (d+1) hd D x)=
      b*(term hp d (by omega) D x - scalar (divided hp d (by omega) 0)*D 0*x^d)+
        term hp d (by omega) D x*diff x := by
  let D' := fun n => D (n+1)
  let F := tail hp (d+1) hd D
  let G := const ((p:(laurentRing p))*b)*tail hp (d+1) hd D'
  let H := tail hp d (by omega) D
  have hc (n : ℕ) : coeff n G.val=diff (coeff n F.val) := by
    change coeff n (C _*tailSeries hp (d+1) hd D')=diff (coeff n (tailSeries hp (d+1) hd D))
    rw [coeff_C_mul]
    by_cases hn : d+1≤n
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
      rw [show n=j+(d+1) by omega,tail_coeff_add,tail_coeff_add]
      change _=euler (_*_)
      rw [euler_mul,show euler (scalar (divided hp (d+1) hd j))=0 from diff_scalar _,zero_mul,zero_add,
        show euler (D j)=_ from hD j]; dsimp [D']; ring
    · rw [tail_coeff_lt _ _ _ _ _ (by omega),tail_coeff_lt _ _ _ _ _ (by omega),mul_zero,map_zero]
  have hr : const (p:(laurentRing p))*tail hp (d+1) hd D'=
      H-const (scalar (divided hp d (by omega) 0)*D 0)*(var p)^d :=
    Subtype.ext (tail_raise hp d hd D)
  have he := congrArg (atPoint x) hr
  simp only [map_mul,map_sub,map_pow,const_at,var_at] at he
  have h := atPoint_chain x F G H hc (deriv_tail hp d hd D).symm
  simp only [G,map_mul,const_at] at h
  change diff (atPoint x F)=b*(atPoint x H-_)+atPoint x H*diff x
  linear_combination h+b*he

theorem tail_identities (hp : 5≤p) (D : ℕ → (laurentRing p)) (L b g : (laurentRing p)) (c : ℤ_[p]) (hc : 2*c=1)
    (hD : ∀ n, diff (D n)=(p:(laurentRing p))*b*D (n+1)) (h : term hp 1 (by decide) D (-L)=g) :
    let S₂ := term hp 2 (by decide) D (-L)
    let S₃ := term hp 3 (by decide) D (-L)
    diff S₂= -g*diff L+(g+L*D 0)*b ∧
    diff S₃= -S₂*diff L+(S₂-scalar c*L^2*D 0)*b := by
  dsimp only
  have h1 : divided hp 1 (by decide) 0=1 := by simpa using divided_spec hp 1 (by decide) 0
  have h2 : divided hp 2 (by decide) 0=c := by
    have hh := divided_spec hp 2 (by decide) 0
    norm_num [Nat.factorial] at hh
    exact mul_left_cancel₀ (by norm_num : (2:ℤ_[p])≠0) (hh.trans hc.symm)
  constructor
  · rw [term_diff hp 1 (by decide) D (-L) b hD,h,h1,map_neg,map_one]; ring
  · rw [term_diff hp 2 (by decide) D (-L) b hD,h2,map_neg]; ring

end
end A372214.Taylor

-- B2TaylorIdentity

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Wz (hp : 5≤p) := Z hp^p

lemma den_w (hp : 5≤p) : IsUnit (1-Wz hp) := by
  simpa only [Wz,pow_one] using unit_denZ hp 1 (by decide) (by omega) 1

lemma den_w3 (hp : 5≤p) : IsUnit (1-Wz hp^3) := by
  simpa only [Wz,pow_one,←pow_mul,Nat.mul_comm 3 p] using unit_denZ hp 3 (by decide) (by omega) 1

def branchD (hp : 5≤p) (c : (ℤ_[p])) := logD (scalar c) (pole (Wz hp) (den_w hp)) (pole (Wz hp^3) (den_w3 hp))

def squareValue (hp : 5≤p) : (laurentRing p) := Wz hp*(1-Wz hp)^4*(↑(den_w3 hp).unit⁻¹:(laurentRing p))^2

lemma square_spec (hp : 5≤p) : squareValue hp*(1-Wz hp^3)^2=Wz hp*(1-Wz hp)^4 := by
  change (_* (↑(den_w3 hp).unit⁻¹:(laurentRing p))^2)*((den_w3 hp).unit:(laurentRing p))^2=_
  rw [mul_assoc,←mul_pow,(den_w3 hp).unit.inv_mul,one_pow,mul_one]

lemma square_unit (hp : 5≤p) : IsUnit (squareValue hp) :=
  (((unit_Z hp).pow p).mul ((den_w hp).pow 4)).mul ((den_w3 hp).unit⁻¹.isUnit.pow 2)

lemma g_squared (hp : 5≤p) : expAt hp (polyG hp)^2*squareValue hp=(s p^p)^2 := by
  let z := Z hp
  let w := Wz hp
  let G := expAt hp (polyG hp)
  let d := (1-z^3)^p
  let a := (1-z)^p
  have hd : IsUnit d := by
    apply IsUnit.pow
    simpa only [pow_zero,pow_one,z] using unit_denZ hp 3 (by decide) (by omega) 0
  have hg : a^2*(1-w^3)=G*(1-w)^2*d := by
    simpa only [a,d,z,w,Wz,Z,G,←pow_mul,Nat.mul_comm p 2,Nat.mul_comm p 3] using g_specialization (p:=p) hp
  have hs : (s p^p)^2*d^2=w*a^4 := by
    have eq := congrArg (fun F : (laurentRing p) => F^p) (branch_square hp)
    simpa only [d,a,w,Wz,z,mul_pow,←pow_mul,Nat.mul_comm p 2,Nat.mul_comm p 4] using eq
  apply (hd.pow 2).mul_right_cancel
  rw [hs]
  apply ((den_w3 hp).pow 2).mul_right_cancel
  change G^2*squareValue hp*d^2*(1-w^3)^2=w*a^4*(1-w^3)^2
  calc
    _ = (squareValue hp*(1-w^3)^2)*G^2*d^2 := by ring
    _ = w*(G*(1-w)^2*d)^2 := by rw [square_spec]; ring
    _ = _ := by rw [←hg]; ring

lemma close_path (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (x : (laurentRing p))
    (hx : Wz hp*expAt hp x=Vz hp) :
    term hp 1 (by decide) (branchD hp c) x=polyG hp := by
  let w := Wz hp
  let v := Vz hp
  let T := term hp 1 (by decide) (branchD hp c) x
  let K := expAt hp T
  let G := expAt hp (polyG hp)
  have hc' : 2*scalar c=1 := by simpa only [map_mul,map_ofNat,map_one] using congrArg (scalar (p:=p)) hc
  have ht := path_identity hp (scalar c) w hc' (den_w hp) (den_w3 hp) x
  change K^2*(1-(w*expAt hp x)^3)^2*(1-w)^4=expAt hp x*(1-w*expAt hp x)^4*(1-w^3)^2 at ht
  rw [hx] at ht
  have ht' : K^2*squareValue hp=(s p^p)^2 := by
    apply ((unit_denV hp 3 (by decide) (by omega)).pow 2).mul_right_cancel
    rw [expanded_square]
    apply ((den_w3 hp).pow 2).mul_right_cancel
    change K^2*squareValue hp*(1-v^3)^2*(1-w^3)^2=v*(1-v)^4*(1-w^3)^2
    calc
      _ = (squareValue hp*(1-w^3)^2)*K^2*(1-v^3)^2 := by ring
      _ = w*(K^2*(1-v^3)^2*(1-w)^4) := by rw [square_spec]; ring
      _ = _ := by rw [ht,←mul_assoc,←mul_assoc,hx]
  have heq : K^2=G^2 := (square_unit hp).mul_right_cancel (ht'.trans (g_squared hp).symm)
  apply expAt_injective hp
  change K=G
  obtain ⟨F,hF⟩ := expAt_quadratic (p:=p) hp
  have two : IsUnit (2:(ℤ_[p])) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
  have hunit : IsUnit (K+G) := by
    apply complete_unit
    intro e
    let r := project (p:=p) e
    have nil : IsNilpotent (p:LaurentAt p e) := by
      refine ⟨e+1,?_⟩
      have hz : (p:Res p e)^(e+1)=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
      simpa only [map_pow,map_natCast,map_zero] using congrArg (HahnSeries.C (Γ:=ℤ)) hz
    let y := r (T+polyG hp+(p:(laurentRing p))*(atPoint T F+atPoint (polyG hp) F))
    have hy : IsNilpotent ((p:LaurentAt p e)*y) := by
      obtain ⟨k,hk⟩ := nil; exact ⟨k,by rw [mul_pow,hk,zero_mul]⟩
    have hu : IsUnit (2:LaurentAt p e) := by
      simpa only [map_ofNat] using two.map (r.comp scalar)
    have hh := hy.isUnit_add_left_of_commute hu (Commute.all ..)
    change IsUnit (r (K+G))
    convert hh using 1
    dsimp only [K,G,y]
    rw [hF,hF]; simp only [map_add,map_mul,map_pow,map_one,map_natCast]; ring
  apply hunit.mul_right_cancel
  linear_combination heq

end
end A372214.Primitive

-- B2BranchDifferential

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def rate (x a : (laurentRing p)) := diff x=a*x

omit [Fact p.Prime] in
lemma rate_mul {x y a b : (laurentRing p)} (hx : rate x a) (hy : rate y b) : rate (x*y) (a+b) := by
  change euler (x*y)=_
  rw [euler_mul,show euler x=a*x from hx,show euler y=b*y from hy]; ring

omit [Fact p.Prime] in
lemma rate_pow {x a : (laurentRing p)} (hx : rate x a) (n : ℕ) : rate (x^n) ((n:(laurentRing p))*a) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,zero_mul]; simpa only [rate,zero_mul] using diff_one (p:=p)
  | succ n ih =>
    rw [pow_succ]; simpa only [Nat.cast_succ,add_mul,one_mul] using rate_mul ih hx

omit [Fact p.Prime] in
lemma rate_den {x a : (laurentRing p)} (hx : rate x a) (h : IsUnit (1-x)) : rate (1-x) (-a*pole x h) := by
  change diff (1-x)=_
  rw [map_sub,diff_one,show diff x=_ from hx,mul_assoc,pole_spec]; ring

lemma rate_exp (hp : 5≤p) (x : (laurentRing p)) : rate (expAt hp x) ((p:(laurentRing p))*diff x) := by
  let E := expR (p:=p) hp
  have hc (n : ℕ) : coeff n (0:restricted p).val=diff (coeff n E.val) := by
    rw [show E.val=_ from expR_series hp,coeff_map,diff_scalar]; exact map_zero _
  have hd : (const (p:(laurentRing p))*E).val=derivative (laurentRing p) E.val := (deriv_expR hp).symm
  have he := atPoint_chain x E 0 (const (p:(laurentRing p))*E) hc hd
  simp only [map_zero,zero_add,map_mul,const_at] at he
  change diff (atPoint x E)=_
  rw [he]; change _=↑p*diff x*atPoint x E; ring

lemma branch_rates (hp : 5≤p) (b : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp) (c : (ℤ_[p])) (hc : 2*c=1) :
    (∀ n, diff (branchD hp c n)=(p:(laurentRing p))*regular b*branchD hp c (n+1)) ∧
    diff (polyG hp)=1-branchD hp c 0*regular b := by
  let w := Wz hp
  let m := (p:(laurentRing p))*regular b
  have hz : rate (Z hp) (regular b) := by
    change euler (regular (branchZ hp))=_
    rw [euler_regular,hb,map_mul]; rfl
  have hw : rate w m := rate_pow hz p
  have hw3 : rate (w^3) (3*m) := rate_pow hw 3
  let a := pole w (den_w hp)
  let t := pole (w^3) (den_w3 hp)
  have ha : diff a=m*(a+a^2) := moebius_diff diff diff_one euler_mul a w m (pole_spec ..) (den_w hp) hw
  have ht : diff t=3*m*(t+t^2) := moebius_diff diff diff_one euler_mul t (w^3) _ (pole_spec ..) (den_w3 hp) hw3
  constructor
  · exact diff_logD diff diff_one euler_mul _ _ a t (diff_scalar c) ha ht
  · let H := expAt hp (polyG hp)^2*squareValue hp
    let d := branchD hp c 0
    have hd : d=scalar c-2*a+3*t := by simp [d,branchD,logD,qval_zero,a,t,w]
    have h2 := congrArg (scalar (p:=p)) hc
    rw [map_mul,map_ofNat,map_one] at h2
    have hn := rate_pow (rate_den hw (den_w hp)) 4
    have hd3 := rate_pow (rate_den hw3 (den_w3 hp)) 2
    have he := rate_pow (rate_exp hp (polyG hp)) 2
    have hs : rate (s p) 1 := by change euler (regular X)=_; rw [euler_regular,theta_X,one_mul]; rfl
    have hsP := rate_pow (rate_pow hs p) 2
    have eq : expAt hp (polyG hp)^2*(w*(1-w)^4)=(s p^p)^2*(1-w^3)^2 := by
      rw [←square_spec,←mul_assoc,g_squared]
    have hL := rate_mul he (rate_mul hw hn)
    have hR := rate_mul hsP hd3
    let K := (s p^p)^2*(1-w^3)^2
    have hK : IsUnit K := (((unit_s (p:=p)).pow p).pow 2).mul ((den_w3 hp).pow 2)
    change diff _=_*_ at hL hR
    rw [eq] at hL
    have hcmp := hK.mul_right_cancel (hL.symm.trans hR)
    apply cancel_nat (2*p) (Nat.mul_ne_zero (by decide) (Fact.out : p.Prime).ne_zero)
    rw [show branchD hp c 0=_ from hd]
    dsimp only [m,t,a] at hcmp ⊢
    push_cast at hcmp ⊢
    linear_combination hcmp+(p:(laurentRing p))*regular b*h2

lemma endpoint (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (hl : constantCoeff L=0) :
    Wz hp*expAt hp (-(regular L))=Vz hp := by
  let z := branchZ hp
  have cc : constantCoeff z=1 := Symmetric.cc_z _ _
  let U := (isUnit_iff_constantCoeff.mpr (cc ▸ isUnit_one) : IsUnit z).unit
  have hz : HasLD U b := hb
  have hi : constantCoeff (↑U⁻¹:(PowerSeries (ℤ_[p])))=1 := by
    have h := congrArg constantCoeff U.inv_mul
    simpa only [map_mul,map_one,show constantCoeff (U:(PowerSeries (ℤ_[p])))=1 from cc,mul_one] using h
  have hneg : theta (-L)= -b-expand p (Fact.out : p.Prime).ne_zero (-b) := by
    rw [show -L=0-L by simp,theta_sub,show theta (0:(PowerSeries (ℤ_[p])))=0 by simpa only [map_zero] using theta_C (0:(ℤ_[p])),hL,map_neg]; ring
  have eq := exponential_ratio hp U⁻¹ hi (-b) (-L) hz.inv hneg (by simp [hl])
  let v := exU p (Fact.out : p.Prime).ne_zero U
  have hE : (U:(PowerSeries (ℤ_[p])))^p*subst (-L) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))=(v:(PowerSeries (ℤ_[p]))) := by
    have he := congrArg (fun F : (PowerSeries (ℤ_[p])) => (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*F) eq
    change (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*(↑U⁻¹:(PowerSeries (ℤ_[p])))^p=(U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*((↑v⁻¹:(PowerSeries (ℤ_[p])))*_) at he
    rw [show (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*(↑U⁻¹:(PowerSeries (ℤ_[p])))^p=(v:(PowerSeries (ℤ_[p]))) by rw [mul_right_comm,←mul_pow,U.mul_inv,one_pow,one_mul],
      mul_assoc ((U:(PowerSeries (ℤ_[p])))^p),←mul_assoc (v:(PowerSeries (ℤ_[p]))),v.mul_inv,one_mul] at he
    exact he.symm
  rw [←map_neg,exp_regular hp _ (by simp [hl])]
  change (branchZ hp)^p*subst (-L) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))=expand p _ (branchZ hp) at hE
  simpa only [Wz,Z,Vz,map_mul,map_pow] using congrArg (regular (p:=p)) hE

end
end A372214.Primitive

-- B2BranchParity

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma reflected_Z (hp : 5≤p) : reflect (Z hp)*Z hp=1 := by
  change reflect (regular _)*regular _=_
  rw [reflect_regular,←map_mul,z_symmetry,map_one]

lemma reflected_fraction (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (j : ℕ) :
    reflect (branchFraction hp a ha hap j)=(-1:(laurentRing p))^(j+1)*branchFraction hp a ha hap j := by
  apply extL; intro e
  let c := HahnSeries.C (Γ:=ℤ) (R:=Res p e)
  let r := reflL (R:=Res p e)
  let t := (project e (Z hp))^a
  let u := (((unit_Z hp).map (project e)).pow a).unit
  have hprod := congrArg (fun x : (laurentRing p) => project e (x^a)) (reflected_Z hp)
  simp only [mul_pow,map_pow,map_mul,one_pow,map_one] at hprod
  have hr : r t=↑u⁻¹ := by
    apply u.isUnit.mul_right_cancel
    rw [u.inv_mul]
    change r ((project e (Z hp))^a)*(project e (Z hp))^a=1
    rw [map_pow]
    exact hprod
  have hden : IsUnit (1-(u:LaurentAt p e)^(p^(e+1))) := branch_den_unit hp a ha hap e (e+1)
  have hdenI : IsUnit (1-(↑u⁻¹:LaurentAt p e)^(p^(e+1))) := by
    rw [←hr,←map_pow,←map_one r,←map_sub r]; exact hden.map r
  have he := evaluate_reverse (p:=p) e j c u hden hdenI
  have hh : r.comp c=c := by
    ext y : 1
    ext k
    change (k.negOnePow:Res p e)*(c y).coeff k=(c y).coeff k
    change _=(HahnSeries.single (0:ℤ) y).coeff k
    change (k.negOnePow:Res p e)*(HahnSeries.single (0:ℤ) y).coeff k=_
    rw [HahnSeries.coeff_single]; split_ifs with h
    · subst k; simp
    · simp
  have hm := congrArg r (eval_mul_den p e j c t hden)
  rw [map_mul,map_sub,map_one,map_pow,hr,Polynomial.hom_eval₂,hh,hr] at hm
  have hi := eval_mul_den p e j c (↑u⁻¹:LaurentAt p e) hdenI
  have hu := hdenI.mul_right_cancel (hm.trans hi.symm)
  rw [he] at hu
  rw [map_mul,map_pow,map_neg,map_one]
  exact hu

lemma even_g (hp : 5≤p) : reflect (polyG hp)=polyG hp := by
  rw [polyG,map_add,map_mul,map_intCast,reflected_fraction,reflected_fraction]; norm_num

lemma odd_H (hp : 5≤p) : reflect (polyH hp)= -polyH hp := by
  rw [polyH,map_add,map_mul,map_mul,map_intCast,reflect_scalar,reflected_fraction,reflected_fraction]
  norm_num; ring

omit [Fact p.Prime] in
lemma reflect_diff (F : (laurentRing p)) : reflect (diff F)=diff (reflect F) := by
  apply extL; intro e; ext k
  change (k.negOnePow:Res p e)*((k:Res p e)*(project e F).coeff k)=
    (k:Res p e)*((k.negOnePow:Res p e)*(project e F).coeff k)
  ring

omit [Fact p.Prime] in
lemma reflection_pole (w : (laurentRing p)) (h : IsUnit (1-w)) (hr : reflect w*w=1) :
    reflect (pole w h)= -1-pole w h := by
  apply h.mul_right_cancel
  have he := congrArg reflect (pole_spec w h)
  rw [map_mul,map_sub,map_one] at he
  linear_combination -w*he-(1+reflect (pole w h))*hr+pole_spec w h

lemma branch_b_unit (hp : 5≤p) (b : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp) : IsUnit (regular b) := by
  have cc : constantCoeff (branchZ hp)=1 := Symmetric.cc_z _ _
  have lin : coeff 1 (branchZ hp)=3 := Symmetric.linear_z _ _
  have b0 := congrArg (coeff 0) hb
  simp only [coeff_theta,Nat.cast_zero,coeff_zero_eq_constantCoeff_apply,map_mul,cc,mul_one] at b0
  have b1 := congrArg (coeff 1) hb
  simp only [coeff_theta,Nat.cast_one,one_mul,coeff_one_mul,cc,b0.symm,mul_zero,add_zero,mul_one,lin] at b1
  apply complete_unit; intro e
  change IsUnit (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ b))
  apply local_unit
  · rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,←b0,map_zero]
  · rw [coeff_map,b1.symm]
    exact (show IsUnit (3:(ℤ_[p])) by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)).map _


lemma odd_tail (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (h0 : constantCoeff L=0)
    (c : (ℤ_[p])) (hc : 2*c=1) :
    let D := branchD hp c
    let S := term hp 2 (by decide) D (-regular L)
    reflect S= -S := by
  intro D S
  let w := Wz hp
  have hr : reflect w*w=1 := by
    change reflect (Z hp^p)*Z hp^p=1
    rw [map_pow,←mul_pow,reflected_Z,one_pow]
  have hr3 : reflect (w^3)*w^3=1 := by rw [map_pow,←mul_pow,hr,one_pow]
  have hc' := congrArg (scalar (p:=p)) hc
  rw [map_mul,map_ofNat,map_one] at hc'
  have hb' : reflect (regular b)= -(regular b) := by
    rw [reflect_regular,eq_neg_of_add_eq_zero_left (input_antipodal hp b hb),map_neg]
  have hsign : ∀ j, reflect (D j)=(-1:(laurentRing p))^(j+1)*D j := by
    intro j
    induction j with
    | zero =>
      change reflect (logD (scalar c) (pole w _) (pole (w^3) _) 0)=(-1:(laurentRing p))^1*logD _ _ _ 0
      simp only [logD,if_true,qval_zero,pow_one,map_add,map_sub,map_mul,map_ofNat,reflect_scalar,
        reflection_pole w (den_w hp) hr,reflection_pole (w^3) (den_w3 hp) hr3]
      norm_num only [if_true,Nat.reduceAdd,pow_one]
      simp only [map_ofNat]
      linear_combination hc'
    | succ j ih =>
      let m := (p:(laurentRing p))*regular b
      have hstep (i : ℕ) : diff (D i)=m*D (i+1) := (branch_rates hp b hb c hc).1 i
      have he := congrArg reflect (hstep j)
      rw [reflect_diff,ih,map_mul reflect,show reflect m= -m by dsimp [m]; rw [map_mul,map_natCast,hb',mul_neg]] at he
      have hh : diff ((-1:(laurentRing p))^(j+1)*D j)=(-1:(laurentRing p))^(j+1)*diff (D j) := by
        simpa only [Int.cast_pow,Int.cast_neg,Int.cast_one] using diff_int_mul ((-1:ℤ)^(j+1)) (D j)
      rw [hh,hstep] at he
      apply cancel_nat p (Fact.out : p.Prime).ne_zero
      apply (branch_b_unit hp b hb).mul_left_cancel
      dsimp only [m] at he
      rw [pow_succ _ (j+1)]
      linear_combination he
  apply reflect_at_odd
  · rw [map_neg,reflect_regular,defect_odd hp b L hb hL h0,map_neg]
  · intro n
    change reflect (coeff n (tailSeries hp 2 (by decide) D))=_*coeff n (tailSeries hp 2 (by decide) D)
    rcases n with _ | n
    · simp [tail_coeff_lt hp 2 (by decide) D 0 (by decide)]
    rcases n with _ | j
    · simp [tail_coeff_lt hp 2 (by decide) D 1 (by decide)]
    rw [show j+1+1=j+2 by omega,tail_coeff_add hp 2 (by decide) D j,map_mul,reflect_scalar,hsign]
    rw [pow_add (-1:(laurentRing p)) j 2,pow_succ (-1:(laurentRing p)) j]
    ring

theorem formula_zero (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta (branchZ hp)=b*branchZ hp)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (h0 : constantCoeff L=0)
    (c : (ℤ_[p])) (hc : 2*c=1) :
    constantCoeff (regularPart (formulaA hp (regular L)
      (term hp 2 (by decide) (branchD hp c) (-regular L))).property)=0 := by
  apply odd_constant_zero
  rw [formulaA,map_add,map_sub,map_mul,reflect_regular,defect_odd hp b L hb hL h0,map_neg,
    even_g,odd_H,odd_tail hp b L hb hL h0 c hc]
  ring

end
end A372214.Primitive

