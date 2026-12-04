import Framing

-- FirstPrimitive

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private lemma deriv_log_mul {R : Type*} [CommRing R] [Algebra ℚ R] :
    derivative R (log R)*(1+X)=1 := by
  ext n
  rw [deriv_log,mul_add,mul_one,map_add,←pow_one (X : PowerSeries R),coeff_mul_X_pow']
  cases n with
  | zero => simp
  | succ n => simp [pow_succ,coeff_one]

private theorem theta_logOf_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : PowerSeries R) (hc : constantCoeff F=1) :
    theta (logOf F)*F=theta F := by
  have ht : HasSubst (F-1) := HasSubst.of_constantCoeff_zero' (by simp [hc])
  have he := congrArg (substAlgHom (R:=R) ht) (deriv_log_mul (R:=R))
  rw [map_mul,map_add,map_one,substAlgHom_X,coe_substAlgHom] at he
  rw [show 1+(F-1)=F by ring] at he
  rw [theta_deriv,logOf_eq,derivative_subst ht,map_sub,derivative_one,sub_zero,theta_deriv]
  linear_combination (X*derivative R F)*he

private lemma theta_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (F : PowerSeries R) :
    theta (map g F)=map g (theta F) := by ext k; simp [coeff_theta]

private lemma map_expand {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (p : ℕ) (hp : p≠0) (F : PowerSeries R) : map g (expand p hp F)=expand p hp (map g F) := by
  ext k
  simp only [coeff_map, coeff_expand]
  split_ifs <;> simp

private theorem descent (hp : 5≤p) (A b : PowerSeries (ℤ_[p]))
    (hb : theta (branchZ hp)=b*branchZ hp)
    (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b) :
    theta (map (algebraMap (ℤ_[p]) (ℚ_[p])) A)=defect hp := by
  let g := algebraMap (ℤ_[p]) (ℚ_[p])
  have hz : IsUnit (zQ hp) := isUnit_iff_constantCoeff.mpr (by rw [cc_zQ]; exact isUnit_one)
  have hlog : theta (logZ hp)= map g b := by
    apply hz.mul_right_cancel
    rw [logZ,theta_logOf_mul _ (cc_zQ hp),zQ,theta_map,hb,map_mul]
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hdiff : theta (theta (map g A)-defect hp)=0 := by
    rw [theta_sub,theta_map,theta_map,ha,map_sub,map_expand,defect,theta_sub,theta_mul,
      theta_C,zero_mul,zero_add,hlog,theta_expand,hlog]
    have hcancel : C ((p:(ℚ_[p]))⁻¹)*(p:PowerSeries (ℚ_[p]))=1 := by
      rw [←map_natCast (C (R:=(ℚ_[p]))),←map_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp0),map_one]
    rw [←mul_assoc,hcancel,one_mul,sub_self]
  have hh := theta_eq_zero hdiff
  have h0 : constantCoeff (theta (map g A)-defect hp)=0 := by
    rw [map_sub,cc_defect,sub_zero,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp
  rw [h0,map_zero] at hh
  exact sub_eq_zero.mp hh

/-- Identify the logarithmic defect for any bounded branch datum. -/
theorem defect_of_bounded (hp : 5≤p) (A b : PowerSeries (ℤ_[p]))
    (hb : theta (branchZ hp)=b*branchZ hp)
    (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b) :
    theta (map (algebraMap (ℤ_[p]) (ℚ_[p])) A)=defect hp := descent hp A b hb ha

/-- The actual logarithmic Frobenius defect on the symmetric branch has a
normalized primitive over the p-adic integers. -/
theorem first_primitive (hp : 5≤p) :
    ∃ A : PowerSeries (ℤ_[p]), constantCoeff A=0 ∧
      theta (map (algebraMap (ℤ_[p]) (ℚ_[p])) A)=defect hp := by
  obtain ⟨b,A,hb,ha⟩ := bounded_branch hp
  refine ⟨A-C (constantCoeff A),by simp,?_⟩
  rw [map_sub,PowerSeries.map_C,theta_sub,theta_C,sub_zero]
  exact descent hp A b hb ha

/-- Every coefficient of the uniquely normalized primitive lies in ℤ_p. -/
theorem canonical_integral (hp : 5≤p) :
    ∃ A : PowerSeries (ℤ_[p]), map (algebraMap (ℤ_[p]) (ℚ_[p])) A = canonical hp := by
  obtain ⟨A,hc,hd⟩ := first_primitive hp
  refine ⟨A,(integral_unique ?_ hd).symm⟩
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,hc,map_zero]

end
end A372214.Primitive

-- LocalizedDerivative

namespace A372214.Cyclotomic
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R]

private lemma eulerL_C (c : R) : eulerL (HahnSeries.C (Γ:=ℤ) c)=0 := by
  ext k
  change (k:R)*(HahnSeries.single (0:ℤ) c).coeff k=0
  rw [HahnSeries.coeff_single]
  split_ifs with h
  · subst k; simp
  · simp

private lemma eulerL_one : eulerL (1:LaurentSeries R)=0 := by
  simpa only [map_one] using eulerL_C (1:R)

private lemma eulerL_sub (A B : LaurentSeries R) : eulerL (A-B)=eulerL A-eulerL B := by
  ext k; simp [mul_sub]

private lemma eulerL_pow_succ (z : LaurentSeries R) (n : ℕ) :
    eulerL (z^(n+1))=(n+1:ℕ)*z^n*eulerL z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ z (n+1),eulerL_mul,ih,pow_succ]
    push_cast; ring

private lemma eval_derivative (F : Polynomial R) (z : LaurentSeries R) :
    eulerL (F.eval₂ HahnSeries.C z) = (F.derivative.eval₂ HahnSeries.C z)*eulerL z := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval₂_add,eulerL_add,hf,hg,derivative_add,Polynomial.eval₂_add,add_mul]
  | monomial k c =>
    rw [Polynomial.eval₂_monomial,eulerL_mul,eulerL_C,zero_mul,zero_add,derivative_monomial]
    cases k with
    | zero => simp [eulerL_one]
    | succ k =>
      rw [eulerL_pow_succ,Polynomial.eval₂_monomial]
      push_cast
      simp only [map_add,map_mul,map_one,map_natCast]
      ring

lemma numerator_derivative {p : ℕ} (hp : p.Prime) (e j : ℕ) :
    X * (numerator p e (j+1)).derivative = numerator p e j := by
  ext k
  have hh := congrArg (PowerSeries.coeff k) (theta_P hp e j)
  simp only [theta,PowerSeries.coeff_mk] at hh
  cases k with
  | zero =>
    simp [numerator,PowerSeries.coeff_trunc,P,weight]
  | succ k =>
    rw [coeff_X_mul,coeff_derivative]
    simp only [numerator,PowerSeries.coeff_trunc]
    split_ifs <;> simp_all [mul_comm]

/-- The denominator has Euler derivative zero at its working precision. -/
theorem evaluated_derivative {p : ℕ} (hp : p.Prime) (e j : ℕ) (z : LaurentAt p e)
    (h : IsUnit (1-z^(p^(e+1)))) :
    z*eulerL (evaluate p e (j+1) HahnSeries.C z h) =
      evaluate p e j HahnSeries.C z h * eulerL z := by
  let N := p^(e+1)
  have hn : 0<N := pow_pos hp.pos _
  have hz : (N:LaurentAt p e)=0 := by
    have hh : (N:Res p e)=0 := ZMod.natCast_self _
    simpa only [map_natCast,map_zero] using congrArg (HahnSeries.C (Γ:=ℤ)) hh
  have hed : eulerL (1-z^N)=0 := by
    rw [eulerL_sub,eulerL_one,show N=(N-1)+1 by omega,eulerL_pow_succ,
      Nat.sub_add_cancel (by omega : 1≤N),hz]
    simp
  have hh := congrArg eulerL (eval_mul_den p e (j+1) HahnSeries.C z h)
  rw [eulerL_mul,hed,mul_zero,add_zero,eval_derivative] at hh
  have ht := congrArg (fun F : Polynomial (Res p e) => F.eval₂ HahnSeries.C z)
    (numerator_derivative hp e j)
  simp only [eval₂_mul,eval₂_X] at ht
  have hs := eval_mul_den p e j HahnSeries.C z h
  apply h.mul_right_cancel
  linear_combination z*hh + eulerL z*ht - eulerL z*hs

end
end A372214.Cyclotomic

-- B1

namespace A372214.B1
open PowerSeries A372214.Cyclotomic A372214.Primitive

/-- Simultaneous realization over the p-adic integers and in the projective
system of Laurent series, with support in nonnegative degrees. -/
theorem regular_first_primitive {p : ℕ} [Fact p.Prime] (hp : 5≤p) :
    ∃ A : PowerSeries ℤ_[p], constantCoeff A=0 ∧
      theta (map (algebraMap ℤ_[p] ℚ_[p]) A)=defect hp ∧
      LaurentCompatible (fun e => place e A) ∧
      ∀ e (k : ℤ), k<0 → ((place e) A).coeff k=0 := by
  obtain ⟨A,h0,he⟩ := first_primitive hp
  exact ⟨A,h0,he,place_compatible A,fun _ _ hk => neg_coeff_regular _ hk⟩

end A372214.B1

-- B2Completion

namespace A372214.Completion
open A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def regular : PowerSeries ℤ_[p] →+* (laurentRing p) where
  toFun F := ⟨fun e => place e F,place_compatible F⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add ..)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul ..)

def scalar : ℤ_[p] →+* (laurentRing p) := regular.comp C

def project (e : ℕ) : (laurentRing p) →+* LaurentAt p e := (Pi.evalRingHom _ e).comp (laurentRing p).subtype

lemma coeff_scalar (c : ℤ_[p]) (e : ℕ) : project e (scalar c) =
    HahnSeries.C (PadicInt.toZModPow (e+1) c) := by
  change HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ (C c))=_
  rw [PowerSeries.map_C,HahnSeries.ofPowerSeries_C]

lemma euler_regular (A : PowerSeries ℤ_[p]) : euler (regular A)=regular (theta A) := by
  apply Subtype.ext
  funext e
  ext k
  by_cases hk : k<0
  · change (k:Res p e)*((place e) A).coeff k=((place e) (theta A)).coeff k
    simp only [place,RingHom.comp_apply,neg_coeff_regular _ hk,mul_zero]
  · lift k to ℕ using (by omega) with k
    change ((k:ℤ):Res p e)*((place e) A).coeff k=((place e) (theta A)).coeff k
    simp [place,HahnSeries.ofPowerSeries_apply_coeff,theta]

lemma coeffLift (F : (laurentRing p)) (k : ℤ) (e : ℕ) :
    PadicInt.toZModPow (e+1) (coeffLimit (scalarAt F.property k))=(project e F).coeff k :=
  limit_spec _ _

omit [Fact p.Prime] in
lemma extL {F G : (laurentRing p)} (h : ∀ e, project e F = project e G) : F=G :=
  Subtype.ext (funext h)

lemma int_torsion (n : ℤ) (hn : n≠0) (F : (laurentRing p)) (h : (n:(laurentRing p))*F=0) : F=0 := by
  apply extL; intro e; ext k
  let y := coeffLimit (scalarAt F.property k)
  have hh : (n:ℤ_[p])*y=0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro d
    cases d with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    | succ d =>
      rw [map_mul,map_intCast,map_zero,show PadicInt.toZModPow (d+1) y=(project d F).coeff k from coeffLift ..]
      have he := congrArg (fun x : (laurentRing p) => (project d x).coeff k) h
      simp only [map_mul,map_intCast,map_zero,HahnSeries.coeff_zero] at he
      simpa only [←map_intCast (HahnSeries.C (Γ:=ℤ) (R:=Res p d)),HahnSeries.C_apply,HahnSeries.coeff_single_zero_mul] using he
  have hy := (mul_eq_zero.mp hh).resolve_left (Int.cast_ne_zero.mpr hn)
  change (project e F).coeff k=_
  rw [←coeffLift,show coeffLimit (scalarAt F.property k)=0 from hy,map_zero,map_zero,HahnSeries.coeff_zero]

lemma regular_of_derivative (F : (laurentRing p)) (L : PowerSeries ℤ_[p]) (h : euler F=regular L) :
    F=regular (regularPart F.property) := by
  apply extL; intro e; ext k
  by_cases hk : k<0
  · have hz : ∀ d (i : ℤ), i<0 → (i:Res p d)*(F.val d).coeff i=0 := by
      intro d i hi
      have eq := congrArg (fun x : (laurentRing p) => (project d x).coeff i) h
      exact eq.trans (neg_coeff_regular _ hi)
    exact (negative_vanish F.property hz e k hk).trans (neg_coeff_regular _ hk).symm
  · lift k to ℕ using (by omega) with k
    change (F.val e).coeff k = (HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map _ _)).coeff k
    rw [HahnSeries.ofPowerSeries_apply_coeff,coeff_map]
    exact (regularPart_coeff F.property e k).symm

end
end A372214.Completion

-- B2Restricted

namespace A372214.Completion
open PowerSeries A372214.Cyclotomic
noncomputable section
variable {p : ℕ}

def Restricted (F : PowerSeries (laurentRing p)) := ∀ e, ∃ P : Polynomial (LaurentAt p e),
    (P : PowerSeries (LaurentAt p e)) = PowerSeries.map (project e) F

abbrev restricted (p : ℕ) : Subring (PowerSeries (laurentRing p)) where
  carrier := {F | Restricted F}
  zero_mem' := fun _ => ⟨0,by simp⟩
  one_mem' := fun _ => ⟨1,by simp⟩
  add_mem' := fun {F G} hF hG e => ⟨(hF e).choose+(hG e).choose,by
    simpa only [Polynomial.coe_add,map_add] using congrArg₂ (·+·) (hF e).choose_spec (hG e).choose_spec⟩
  neg_mem' := fun {F} hF e => ⟨-(hF e).choose,by
    simpa only [Polynomial.coe_neg,map_neg] using congrArg Neg.neg (hF e).choose_spec⟩
  mul_mem' := fun {F G} hF hG e => ⟨(hF e).choose*(hG e).choose,by
    simpa only [Polynomial.coe_mul,map_mul] using congrArg₂ (·*·) (hF e).choose_spec (hG e).choose_spec⟩

abbrev pol (e : ℕ) (F : restricted p) := (F.property e).choose

lemma pol_spec (e : ℕ) (F : restricted p) :
    ((pol e F) : PowerSeries (LaurentAt p e))=PowerSeries.map (project e) F.val := (F.property e).choose_spec

lemma pol_coeff (e n : ℕ) (F : restricted p) :
    (pol e F).coeff n=project e (coeff n F.val) := by
  simpa only [Polynomial.coeff_coe,coeff_map] using congrArg (coeff n) (pol_spec e F)

def polHom (e : ℕ) : restricted p →+* Polynomial (LaurentAt p e) where
  toFun := pol e
  map_zero' := by ext n; simp [pol_coeff]
  map_one' := by
    apply Polynomial.coe_injective
    rw [pol_spec,Polynomial.coe_one]; exact map_one _
  map_add' F G := by ext n; simp [pol_coeff]
  map_mul' F G := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul,pol_spec,pol_spec,pol_spec]; exact map_mul ..

lemma project_reduce (x : (laurentRing p)) {e E : ℕ} (h : e≤E) :
    mapL (reduce p e E h) (project E x) = project e x := HahnSeries.ext (funext (x.property e E h))

def atPoint (x : (laurentRing p)) : restricted p →+* (laurentRing p) where
  toFun F := ⟨fun e => (pol e F).eval (project e x), by
    intro e E h k
    let r := mapL (reduce p e E h)
    have he : (pol E F).map r=pol e F := by
      ext n
      rw [Polynomial.coeff_map,pol_coeff,pol_coeff,project_reduce]
    have hh : r ((pol E F).eval (project E x))=(pol e F).eval (project e x) := by
      rw [←he,←project_reduce x h,Polynomial.eval_map,Polynomial.eval,Polynomial.hom_eval₂]; rfl
    exact congrArg (fun z : LaurentAt p e => z.coeff k) hh⟩
  map_zero' := extL fun e => map_zero ((Polynomial.evalRingHom (project e x)).comp (polHom e))
  map_one' := extL fun e => map_one ((Polynomial.evalRingHom (project e x)).comp (polHom e))
  map_add' F G := extL fun e => map_add ((Polynomial.evalRingHom (project e x)).comp (polHom e)) F G
  map_mul' F G := extL fun e => map_mul ((Polynomial.evalRingHom (project e x)).comp (polHom e)) F G

lemma restricted_of_decay (F : PowerSeries (laurentRing p))
    (h : ∀ e, ∃ N : ℕ, ∀ n≥N, project e (coeff n F)=0) : Restricted F := by
  intro e
  obtain ⟨N,hN⟩ := h e
  refine ⟨trunc N (PowerSeries.map (project e) F),?_⟩
  ext n
  by_cases hn : n<N
  · simp [coeff_trunc,hn]
  · simp [coeff_trunc,hn,hN n (by omega)]


def const (a : (laurentRing p)) : restricted p :=
  ⟨C a,fun e => ⟨Polynomial.C (project e a),by rw [PowerSeries.map_C,Polynomial.coe_C]⟩⟩

lemma const_at (a x : (laurentRing p)) : atPoint x (const a)=a := by
  apply extL; intro e
  have h : pol e (const a)=Polynomial.C (project e a) := by
    apply Polynomial.coe_injective
    rw [pol_spec,Polynomial.coe_C]
    exact PowerSeries.map_C ..
  change (pol e (const a)).eval _=_
  rw [h,Polynomial.eval_C]

def var (p : ℕ) : restricted p :=
  ⟨X,fun e => ⟨Polynomial.X,by rw [PowerSeries.map_X,Polynomial.coe_X]⟩⟩

lemma var_at (x : (laurentRing p)) : atPoint x (var p)=x := by
  apply extL; intro e
  have h : pol e (var p)=Polynomial.X := by
    apply Polynomial.coe_injective
    rw [pol_spec,Polynomial.coe_X]
    exact PowerSeries.map_X _
  change (pol e (var p)).eval _=_
  rw [h,Polynomial.eval_X]

lemma comp_spec (F G : restricted p) (h : constantCoeff G.val=0) (e : ℕ) :
    (((pol e F).comp (pol e G)):PowerSeries (LaurentAt p e))=PowerSeries.map (project e) (subst G.val F.val) := by
  have hG : constantCoeff ((pol e G):PowerSeries (LaurentAt p e))=0 := by
    rw [pol_spec,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h,map_zero]
  have hm : PowerSeries.map (project e) (subst G.val F.val)=subst (PowerSeries.map (project e) G.val) (PowerSeries.map (project e) F.val) :=
    PowerSeries.map_subst (h:=project e) (HasSubst.of_constantCoeff_zero' h) F.val
  rw [hm,←pol_spec,←pol_spec,
    PowerSeries.subst_coe (HasSubst.of_constantCoeff_zero' hG)]
  change _=Polynomial.eval₂ C _ _
  induction pol e F using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.add_comp,Polynomial.coe_add,Polynomial.eval₂_add,hf,hg]
  | monomial k a => simp [Polynomial.monomial_comp,Polynomial.eval₂_monomial]

def compR (F G : restricted p) (h : constantCoeff G.val=0) : restricted p :=
  ⟨subst G.val F.val, fun e => ⟨_,comp_spec F G h e⟩⟩

lemma comp_at (F G : restricted p) (h : constantCoeff G.val=0) (x : (laurentRing p)) :
    atPoint x (compR F G h)=atPoint (atPoint x G) F := by
  apply extL; intro e
  have he : pol e (compR F G h)=(pol e F).comp (pol e G) := by
    apply Polynomial.coe_injective
    exact (pol_spec e _).trans (comp_spec F G h e).symm
  change (pol e (compR F G h)).eval _=(pol e F).eval ((pol e G).eval _)
  rw [he,Polynomial.eval_comp]

end
end A372214.Completion

-- B2Chain

namespace A372214.Completion
open PowerSeries A372214.Cyclotomic
noncomputable section

variable {R : Type*} [CommRing R]
def coefficientDiff (d : R →+ R) (F : Polynomial R) : Polynomial R :=
  ⟨⟨Finsupp.mapRange d d.map_zero F.toFinsupp.coeff⟩⟩

lemma coefficientDiff_coeff (d : R →+ R) (F : Polynomial R) (i : ℕ) :
    (coefficientDiff d F).coeff i=d (F.coeff i) := rfl

lemma chain_poly (d : R →+ R) (h1 : d 1=0)
    (hprod : ∀ a b, d (a*b)=d a*b+a*d b) (F : Polynomial R) (x : R) :
    d (F.eval x)=(coefficientDiff d F).eval x+F.derivative.eval x*d x := by
  have hp (n : ℕ) : d (x^(n+1))=(n+1:ℕ)*x^n*d x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ _ (n+1),hprod,ih,pow_succ]; push_cast; ring
  induction F using Polynomial.induction_on' with
  | add F G hf hg =>
    have h : coefficientDiff d (F+G)=coefficientDiff d F+coefficientDiff d G := by
      ext i; simp [coefficientDiff_coeff]
    rw [Polynomial.eval_add,map_add,h,Polynomial.eval_add,Polynomial.derivative_add,Polynomial.eval_add,hf,hg]
    ring
  | monomial n c =>
    have h : coefficientDiff d (Polynomial.monomial n c)=Polynomial.monomial n (d c) := by
      ext i; simp only [coefficientDiff_coeff,Polynomial.coeff_monomial]
      split_ifs <;> simp
    rw [h,Polynomial.derivative_monomial]
    simp only [Polynomial.eval_monomial,hprod]
    cases n with
    | zero => simp [h1]
    | succ n => rw [hp]; simp; ring

def diffL : LaurentSeries R →+ LaurentSeries R where
  toFun := eulerL
  map_zero' := by ext k; simp
  map_add' := eulerL_add

def diff {p : ℕ} : laurentRing p →+ laurentRing p where
  toFun := euler
  map_zero' := extL fun _ => diffL.map_zero
  map_add' := euler_add

lemma diff_one {p : ℕ} : diff (1:laurentRing p)=0 := by
  have h := euler_mul (1:laurentRing p) 1
  simp only [one_mul,mul_one] at h
  change euler (1:laurentRing p)=0
  linear_combination -h

lemma diff_scalar {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) : diff (scalar a)=0 := by
  change euler (regular (C a))=0
  rw [euler_regular,Framing.theta_C,map_zero]

lemma atPoint_chain {p : ℕ} (x : laurentRing p) (F G H : restricted p)
    (hg : ∀ n, coeff n G.val=diff (coeff n F.val))
    (hh : H.val=derivative _ F.val) :
    diff (atPoint x F)=atPoint x G+atPoint x H*diff x := by
  apply extL; intro e
  have hG : pol e G=coefficientDiff diffL (pol e F) := by
    ext i : 1
    rw [pol_coeff,coefficientDiff_coeff,pol_coeff,hg]
    rfl
  have hH : pol e H=(pol e F).derivative := by
    ext i : 1
    rw [pol_coeff,Polynomial.coeff_derivative,pol_coeff,hh,coeff_derivative,map_mul,map_add,map_natCast,map_one]
  change diffL ((pol e F).eval (project e x))=(pol e G).eval _+(pol e H).eval _*diffL (project e x)
  rw [hG,hH]
  apply chain_poly _ _ eulerL_mul
  have h := eulerL_mul (1:LaurentAt p e) 1
  simpa [diffL] using h

end
end A372214.Completion

-- B2Polylogs

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def polyG (hp : 5≤p) : (laurentRing p) := ((-2:ℤ):(laurentRing p))*branchFraction hp 1 (by decide) (by omega) 1+
  branchFraction hp 3 (by decide) (by omega) 1

def third (hp : 5≤p) : (ℤ_[p]) := ↑(padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)).unit⁻¹

lemma third_spec (hp : 5≤p) : (3:(ℤ_[p]))*third hp=1 :=
  (padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)).unit.mul_inv

def polyH (hp : 5≤p) : (laurentRing p) := ((-2:ℤ):(laurentRing p))*branchFraction hp 1 (by decide) (by omega) 2+
  scalar (third hp)*branchFraction hp 3 (by decide) (by omega) 2

def polyT (hp : 5≤p) : (laurentRing p) := ((-2:ℤ):(laurentRing p))*branchFraction hp 1 (by decide) (by omega) 3+
  scalar (third hp)^2*branchFraction hp 3 (by decide) (by omega) 3

lemma diff_fraction (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (j : ℕ)
    (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp) :
    diff (branchFraction hp a ha hap (j+1))=
      (a:(laurentRing p))*regular b*branchFraction hp a ha hap j := by
  let Z := branchZ hp
  have hU : IsUnit Z := isUnit_iff_constantCoeff.mpr (by rw [show constantCoeff Z=1 from Symmetric.cc_z _ _]; exact isUnit_one)
  have hpow : theta (Z^a)=(a:PowerSeries (ℤ_[p]))*b*Z^a := by
    have h : HasLD hU.unit b := hb
    exact h.pow a
  apply extL; intro e
  have hz : eulerL ((place e Z)^a)=(a:LaurentAt p e)*place e b*(place e Z)^a := by
    have eq := congrArg (project e) (euler_regular (Z^a))
    change eulerL (place e (Z^a))=place e (theta (Z^a)) at eq
    simpa [hpow] using eq
  have he := evaluated_derivative (Fact.out : p.Prime) e j ((place e Z)^a) (branch_den_unit hp a ha hap e (e+1))
  apply ((hU.map (place e)).pow a).mul_left_cancel
  rw [hz] at he
  change (place e Z)^a*eulerL _=(place e Z)^a*project e _
  rw [map_mul,map_mul,map_natCast]
  exact he.trans (show _ = _ from by
    change project e (branchFraction hp a ha hap j)*((a:LaurentAt p e)*place e b*(place e Z)^a) = _
    change _=(place e Z)^a*((a:LaurentAt p e)*place e b*project e (branchFraction hp a ha hap j))
    ring)

lemma diff_int_mul (n : ℤ) (F : (laurentRing p)) : diff ((n:(laurentRing p))*F)=(n:(laurentRing p))*diff F := by
  simpa only [zsmul_eq_mul] using map_zsmul (diff (p:=p)) n F

lemma diff_scalar_mul (a : (ℤ_[p])) (F : (laurentRing p)) : diff (scalar a*F)=scalar a*diff F := by
  change euler _=_
  rw [euler_mul,show euler (scalar a)=0 from diff_scalar a,zero_mul,zero_add]; rfl

lemma diff_H (hp : 5≤p) (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp) :
    diff (polyH hp)=polyG hp*regular b := by
  have ht := congrArg (scalar (p:=p)) (third_spec hp)
  rw [map_mul,map_ofNat,map_one] at ht
  unfold polyH
  rw [map_add,diff_int_mul,diff_scalar_mul,diff_fraction hp 1 _ _ 1 b hb,diff_fraction hp 3 _ _ 1 b hb]
  dsimp only [polyG]
  push_cast
  linear_combination regular b*branchFraction hp 3 (by decide) (by omega) 1*ht

lemma diff_T (hp : 5≤p) (b : PowerSeries (ℤ_[p])) (hb : theta (branchZ hp)=b*branchZ hp) :
    diff (polyT hp)=polyH hp*regular b := by
  have ht := congrArg (scalar (p:=p)) (third_spec hp)
  rw [map_mul,map_ofNat,map_one] at ht
  unfold polyT
  rw [←map_pow,map_add,diff_int_mul,diff_scalar_mul,diff_fraction hp 1 _ _ 2 b hb,diff_fraction hp 3 _ _ 2 b hb,map_pow]
  dsimp only [polyH]
  push_cast
  linear_combination scalar (third hp)*regular b*branchFraction hp 3 (by decide) (by omega) 2*ht

end
end A372214.Primitive

-- B2FreeLog

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def freeP : (PowerSeries (ℤ_[p])) := mk fun k =>
  if h : p∣k then 0 else ↑(unit_of_not_dvd h).unit⁻¹

lemma freeP_reduce (e : ℕ) : PowerSeries.map (PadicInt.toZModPow (e+1)) (freeP (p:=p))=P p e 1 := by
  ext k
  rw [coeff_map]
  simp only [freeP,P,coeff_mk,weight]
  split_ifs with h
  · simp
  let u := (unit_of_not_dvd (p:=p) h).unit
  let c := PadicInt.toZModPow (p:=p) (e+1)
  let v := Units.map c.toMonoidHom u
  have hv : (v:Res p e)=k := map_natCast c k
  rw [pow_one,←hv,ZMod.inv_coe_unit]
  exact congrArg Units.val (map_inv (Units.map c.toMonoidHom) u)

lemma freeP_zero : constantCoeff (freeP (p:=p))=0 := by
  rw [←coeff_zero_eq_constantCoeff_apply]; simp [freeP]

def freeBeta : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k then -1 else 0

lemma freeBeta_ld : HasLD (cycloUnit 1 (by decide) : (PowerSeries (ℤ_[p]))ˣ) freeBeta := by
  change theta (1-X^1)=freeBeta*(1-X^1)
  rw [pow_one,mul_sub,mul_one,theta_sub,theta_one,theta_X]
  ext k
  rw [map_sub,map_sub,←pow_one (X:(PowerSeries (ℤ_[p]))),coeff_mul_X_pow']
  cases k with
  | zero => simp [freeBeta]
  | succ n => cases n <;> simp [freeBeta,coeff_X]

lemma freeP_deriv : theta (-freeP (p:=p))=freeBeta-expand p (Fact.out : p.Prime).ne_zero freeBeta := by
  ext k
  simp only [coeff_theta,map_neg,map_sub,coeff_expand,freeP,freeBeta,coeff_mk]
  by_cases hk : p∣k
  · rw [dif_pos hk,if_pos hk,neg_zero,mul_zero]
    obtain ⟨n,rfl⟩ := hk
    rw [Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
    cases n with
    | zero => simp
    | succ n => simp [Nat.mul_pos (Fact.out : p.Prime).pos]
  · rw [dif_neg hk,if_neg hk,sub_zero,if_pos (Nat.pos_of_ne_zero (fun (h : k=0) => hk (h.symm ▸ dvd_zero _)))]
    let u := (unit_of_not_dvd (p:=p) hk).unit
    change (u:(ℤ_[p]))* -(↑u⁻¹:(ℤ_[p]))= -1
    rw [mul_neg,u.mul_inv]

theorem exponential_ratio (hp : 5≤p) (U : (PowerSeries (ℤ_[p]))ˣ) (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1)
    (b L : (PowerSeries (ℤ_[p]))) (hb : HasLD U b) (hl : theta L=b-expand p (Fact.out : p.Prime).ne_zero b)
    (h0 : constantCoeff L=0) :
    (U:(PowerSeries (ℤ_[p])))^p=expand p (Fact.out : p.Prime).ne_zero (U:(PowerSeries (ℤ_[p])))*subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) := by
  let E := subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _))
  have he : constantCoeff E=1 := by
    rw [show constantCoeff E=constantCoeff (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) from cc_subst_eq h0 _]
    simp [smallExp,expCoeff,←coeff_zero_eq_constantCoeff_apply]
  let V := (isUnit_iff_constantCoeff.mpr (he ▸ isUnit_one) : IsUnit E).unit
  have hv : HasLD V (C (p:(ℤ_[p]))*theta L) := exp_subst_ld hp _ _ L h0
  let W := exU p (Fact.out : p.Prime).ne_zero U
  have hw := (hb.expand p (Fact.out : p.Prime).ne_zero).mul hv
  have heq : U^p=W*V := by
    apply ld_unique (hb.pow p) (hw.congr ?_)
    · change constantCoeff ((U:(PowerSeries (ℤ_[p])))^p)=constantCoeff (expand p _ (U:(PowerSeries (ℤ_[p])))*E)
      rw [map_mul,he,mul_one,map_pow,hc,one_pow,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,coeff_zero_eq_constantCoeff_apply,hc]
    · rw [hl,map_natCast]; ring
  exact congrArg Units.val heq

def freeG : (PowerSeries (ℤ_[p])) := -2*freeP+expand 3 (by decide) (freeP (p:=p))

def freeHUnit : (PowerSeries (ℤ_[p]))ˣ := (cycloUnit 1 (by decide))^2*(exU 3 (by decide) (cycloUnit 1 (by decide)))⁻¹

lemma free_ratio (hp : 5≤p) :
    (1-(X:(PowerSeries (ℤ_[p]))))^(2*p)*(1-X^(3*p))=
      subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _))*(1-X^p)^2*(1-X^3)^p := by
  let U : (PowerSeries (ℤ_[p]))ˣ := cycloUnit 1 (by decide)
  let V := exU 3 (by decide) U
  let W := freeHUnit (p:=p)
  let b := (2:(PowerSeries (ℤ_[p])))*freeBeta-3*expand 3 (by decide) (freeBeta (p:=p))
  have hU : (U:(PowerSeries (ℤ_[p])))=1-X := by change 1-X^1=_; rw [pow_one]
  have hV : (V:(PowerSeries (ℤ_[p])))=1-X^3 := by
    change expand 3 _ (U:(PowerSeries (ℤ_[p])))=_
    rw [hU,map_sub,map_one,expand_X]
  have hW : (W:(PowerSeries (ℤ_[p])))*(1-X^3)=(1-X)^2 := by
    rw [←hU,←hV]; change ((U:(PowerSeries (ℤ_[p])))^2*↑V⁻¹)*(V:(PowerSeries (ℤ_[p])))=_
    rw [mul_assoc,V.inv_mul,mul_one]
  have hc : constantCoeff (W:(PowerSeries (ℤ_[p])))=1 := by simpa using congrArg constantCoeff hW
  have hb : HasLD W b := by
    apply (((freeBeta_ld (p:=p)).pow 2).mul ((freeBeta_ld (p:=p)).expand 3 (by decide)).inv).congr
    simp only [b,sub_eq_add_neg]; norm_num
  have hL : theta (freeG (p:=p))=b-expand p (Fact.out : p.Prime).ne_zero b := by
    have h := freeP_deriv (p:=p)
    rw [show -freeP (p:=p)=0-freeP by simp,theta_sub,show theta (0:(PowerSeries (ℤ_[p])))=0 by simpa only [map_zero] using theta_C (0:(ℤ_[p]))] at h
    have hc' : expand 3 (by decide) (expand p (Fact.out : p.Prime).ne_zero (freeBeta (p:=p)))=
        expand p (Fact.out : p.Prime).ne_zero (expand 3 (by decide) freeBeta) := by
      simp only [←expand_mul,Nat.mul_comm 3 p]
    have hd : theta (freeP (p:=p))= expand p (Fact.out : p.Prime).ne_zero freeBeta-freeBeta := by linear_combination -h
    unfold freeG b
    rw [theta_add,theta_mul,show theta (-2:(PowerSeries (ℤ_[p])))=0 by simpa only [map_neg,map_ofNat] using theta_C (-2:(ℤ_[p])),theta_expand,hd,map_sub,map_sub,map_mul,map_mul,hc']
    simp only [map_ofNat]; push_cast; ring
  have hl0 : constantCoeff (freeG (p:=p))=0 := by
    rw [freeG,map_add,map_mul,freeP_zero,mul_zero,zero_add,←coeff_zero_eq_constantCoeff_apply,
      coeff_expand,if_pos (dvd_zero _),Nat.zero_div,coeff_zero_eq_constantCoeff_apply,freeP_zero]
  have eq := exponential_ratio hp W hc b freeG hb hL hl0
  have ew := congrArg (expand p (Fact.out : p.Prime).ne_zero) hW
  simp only [map_mul,map_sub,map_pow,map_one,expand_X,←pow_mul] at ew
  have hwP := congrArg (fun A : (PowerSeries (ℤ_[p])) => A^p) hW
  simp only [mul_pow,←pow_mul] at hwP
  rw [Nat.mul_comm p 3] at ew
  rw [←hwP,eq]
  linear_combination subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _))*(1-X^3)^p*ew


end
end A372214.Primitive

-- B2Exponential

namespace A372214.Primitive
open PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
lemma factorial_three (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N) (j : ℕ) :
    (((j+3).factorial:ℕ):ℤ_[p]) ∣ N^j := by
  let k := (j+3).factorial
  let v := padicValNat p k
  have hk : k≠0 := Nat.factorial_ne_zero _
  obtain ⟨u,hu⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  have hunit : ¬p∣u := by
    intro hd
    apply pow_succ_padicValNat_not_dvd hk (p:=p)
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ hd).trans (dvd_of_eq hu.symm)
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n:=j+3) (by omega)
  have hb := Nat.mul_le_mul_right (padicValNat p k) (show 4≤p-1 by omega)
  have hv : v≤j := by dsimp [v,k] at *; omega
  have hcast : (k:ℤ_[p])=(p:ℤ_[p])^v*(u:ℤ_[p]) := by exact_mod_cast hu
  change (k:ℤ_[p]) ∣ _
  rw [hcast]
  have h : (p:ℤ_[p])^v∣N^j := (pow_dvd_pow _ hv).trans (pow_dvd_pow_of_dvd hN _)
  obtain ⟨t,ht⟩ := h
  let uU := (unit_of_not_dvd hunit).unit
  refine ⟨↑uU⁻¹*t,?_⟩
  change N^j=(p:ℤ_[p])^v*↑uU*(↑uU⁻¹*t)
  simp [mul_assoc,←mul_assoc (uU:ℤ_[p]),ht]


lemma cubic_expansion (hp : 5≤p) (N : ℤ_[p]) (hN : (p:ℤ_[p])∣N)
    (c : ℤ_[p]) (hc : 2*c=1) :
    ∃ T : PowerSeries ℤ_[p], smallExp hp N hN =
      1+C N*X+C (N^2*c)*X^2+C (N^3)*T := by
  let T := mk (fun n => match n with
    | 0 | 1 | 2 => (0:ℤ_[p])
    | k+3 => (factorial_three hp N hN k).choose)
  refine ⟨T,?_⟩
  ext k
  simp only [smallExp,coeff_mk,map_add,coeff_C_mul,coeff_X,coeff_X_pow,coeff_one]
  match k with
  | 0 | 1 => simp [T,expCoeff]
  | 2 =>
    have h := factorial_mul_coeff hp N hN 2
    norm_num [Nat.factorial] at h
    simp [T]
    linear_combination c*h-expCoeff hp N hN 2*hc
  | k+3 =>
    simp [T]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) :
      (((k+3).factorial:ℕ):ℤ_[p])≠0)
    rw [factorial_mul_coeff]
    have hh := (factorial_three hp N hN k).choose_spec
    rw [pow_add]
    linear_combination N^3*hh

end
end A372214.Primitive

-- B2TaylorCoefficients

namespace A372214.Taylor
open A372214.Primitive A372214.Completion A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma factorial_bound (hp : 5≤p) (d j : ℕ) (hd : d≤3) :
    (((j+d).factorial:ℕ):(ℤ_[p]))∣(p:(ℤ_[p]))^j := by
  have h : (j+d).factorial∣(j+3).factorial := Nat.factorial_dvd_factorial (by omega)
  exact (show (((j+d).factorial:ℕ):(ℤ_[p]))∣(((j+3).factorial:ℕ):(ℤ_[p])) by exact (Nat.castRingHom (ℤ_[p])).map_dvd h).trans
    (factorial_three hp _ (dvd_refl _) j)

def divided (hp : 5≤p) (d : ℕ) (hd : d≤3) (j : ℕ) : (ℤ_[p]) := (factorial_bound hp d j hd).choose

lemma divided_spec (hp : 5≤p) (d : ℕ) (hd : d≤3) (j : ℕ) :
    ((j+d).factorial:(ℤ_[p]))*divided hp d hd j=(p:(ℤ_[p]))^j := (factorial_bound hp d j hd).choose_spec.symm

lemma divided_vanish (hp : 5≤p) (d : ℕ) (hd : d≤3) (e j : ℕ) (hj : 4*(e+2)≤j) :
    PadicInt.toZModPow (e+1) (divided hp d hd j)=0 := by
  let k := (j+d).factorial
  let v := padicValNat p k
  have hk : k≠0 := Nat.factorial_ne_zero _
  obtain ⟨u,hu⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  have hunit : ¬p∣u := by
    intro h
    apply pow_succ_padicValNat_not_dvd hk (p:=p)
    rw [pow_succ]
    exact (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hu.symm)
  have hval := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n:=j+d) (by omega)
  have hb := Nat.mul_le_mul_right (padicValNat p k) (show 4≤p-1 by omega)
  have hv : v+(e+1)≤j := by dsimp [v,k] at *; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
  let U := (unit_of_not_dvd (p:=p) hunit).unit
  have hcast : ((j+d).factorial:(ℤ_[p]))=(p:(ℤ_[p]))^v*↑U := by
    change (k:(ℤ_[p]))=(p:(ℤ_[p]))^v*(u:(ℤ_[p]))
    exact_mod_cast hu
  have eq := divided_spec hp d hd j
  rw [hcast,mul_assoc] at eq
  nth_rw 2 [ht] at eq
  rw [pow_add,pow_add,mul_assoc] at eq
  have he := mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) eq
  change divided hp d hd j ∈ RingHom.ker (PadicInt.toZModPow (e+1))
  rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  refine ⟨(↑U⁻¹:(ℤ_[p]))*(p:(ℤ_[p]))^t,?_⟩
  apply U.isUnit.mul_left_cancel
  rw [he]
  linear_combination -((p:(ℤ_[p]))^(e+1)*(p:(ℤ_[p]))^t)*U.mul_inv

lemma divided_shift (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (j : ℕ) :
    (j+d+1:ℕ)*divided hp (d+1) hd j=divided hp d (by omega) j := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j+d)) :
    ((j+d).factorial:(ℤ_[p]))≠0)
  rw [divided_spec]
  have h := divided_spec hp (d+1) hd j
  rw [←Nat.add_assoc,Nat.factorial_succ,Nat.cast_mul] at h
  linear_combination h

lemma divided_raise (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (j : ℕ) :
    (p:(ℤ_[p]))*divided hp (d+1) hd j=divided hp d (by omega) (j+1) := by
  have he : j+1+d=j+(d+1) := by omega
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j+1+d)) :
    ((j+1+d).factorial:(ℤ_[p]))≠0)
  rw [divided_spec,he,pow_succ]
  linear_combination (p:(ℤ_[p]))*divided_spec hp (d+1) hd j

end
end A372214.Taylor

-- B2Tails

namespace A372214.Taylor
open A372214.Completion A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def tailSeries (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) : PowerSeries (laurentRing p) :=
  X^d*mk (fun j => scalar (divided hp d hd j)*D j)

lemma tail_coeff_add (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) (j : ℕ) :
    coeff (j+d) (tailSeries hp d hd D)=scalar (divided hp d hd j)*D j := by
  simp [tailSeries,coeff_X_pow_mul']

lemma tail_coeff_lt (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) (j : ℕ) (hj : j<d) :
    coeff j (tailSeries hp d hd D)=0 := by simp [tailSeries,coeff_X_pow_mul',Nat.not_le.mpr hj]

def tail (hp : 5≤p) (d : ℕ) (hd : d≤3) (D : ℕ → (laurentRing p)) : restricted p :=
  ⟨tailSeries hp d hd D,restricted_of_decay _ (fun e => by
    refine ⟨4*(e+2)+d,?_⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show d≤n by omega)
    rw [Nat.add_comm d j,tail_coeff_add,map_mul,coeff_scalar,divided_vanish hp d hd e j (by omega),map_zero,zero_mul])⟩

theorem deriv_tail (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (D : ℕ → (laurentRing p)) :
    derivative (laurentRing p) (tailSeries hp (d+1) hd D)=tailSeries hp d (by omega) D := by
  ext n : 1
  rw [coeff_derivative]
  by_cases h : d≤n
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm d j,Nat.add_assoc,tail_coeff_add,tail_coeff_add]
    have eq := congrArg (scalar (p:=p)) (divided_shift hp d hd j)
    rw [map_mul,map_natCast] at eq
    push_cast at eq ⊢
    linear_combination D j*eq
  · rw [tail_coeff_lt _ _ _ _ _ (by omega),tail_coeff_lt _ _ _ _ _ (by omega),zero_mul]

lemma tail_raise (hp : 5≤p) (d : ℕ) (hd : d+1≤3) (D : ℕ → (laurentRing p)) :
    C (p:(laurentRing p))*tailSeries hp (d+1) hd (fun n => D (n+1))=
      tailSeries hp d (by omega) D - C (scalar (divided hp d (by omega) 0)*D 0)*X^d := by
  ext n : 1
  rw [coeff_C_mul,map_sub,coeff_C_mul,coeff_X_pow]
  rcases lt_trichotomy n d with hl | rfl | hg
  · rw [tail_coeff_lt _ _ _ _ _ (by omega),tail_coeff_lt _ _ _ _ _ hl]
    simp [Nat.ne_of_lt hl]
  · rw [tail_coeff_lt _ _ _ _ _ (by omega)]
    simp [show coeff n (tailSeries hp n (by omega) D)=_ from (by simpa using tail_coeff_add hp n (by omega) D 0)]
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show d+1≤n by omega)
    rw [show n=j+(d+1) by omega,tail_coeff_add,show j+(d+1)=j+1+d by omega,tail_coeff_add]
    have eq := congrArg (scalar (p:=p)) (divided_raise hp d hd j)
    rw [map_mul,map_natCast] at eq
    simp only [if_neg (show ¬j+1+d=d by omega),mul_zero,sub_zero,←mul_assoc,eq]
    
end
end A372214.Taylor

-- B2UniformExp

namespace A372214.Taylor
open A372214.Cyclotomic A372214.Completion A372214.Primitive PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def expR (hp : 5≤p) : restricted p := tail hp 0 (by decide) (fun _ => 1)

lemma expR_series (hp : 5≤p) :
    (expR hp).val = PowerSeries.map scalar (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) := by
  ext n : 1
  rw [coeff_map]
  change coeff n (tailSeries hp 0 (by decide) (fun _ => (1:(laurentRing p)))) = scalar (coeff n (mk (expCoeff hp (p:(ℤ_[p])) (dvd_refl _))))
  rw [coeff_mk,show coeff n (tailSeries hp 0 (by decide) (fun _ => (1:(laurentRing p))))=_ from tail_coeff_add hp 0 (by decide) (fun _ => (1:(laurentRing p))) n,mul_one]
  apply congrArg scalar
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:(ℤ_[p]))≠0)
  exact (divided_spec hp 0 (by decide) n).trans (factorial_mul_coeff hp (p:(ℤ_[p])) (dvd_refl _) n).symm

def expAt (hp : 5≤p) (x : (laurentRing p)) : (laurentRing p) := atPoint x (expR hp)

lemma expAt_quadratic (hp : 5≤p) :
    ∃ F : restricted p, ∀ x : (laurentRing p), expAt hp x=1+(p:(laurentRing p))*x+(p:(laurentRing p))^2*atPoint x F := by
  let D : ℕ → (laurentRing p) := fun _ => 1
  let F := tail hp 2 (by decide) D
  refine ⟨F,?_⟩
  have h0 := tail_raise hp 0 (by decide) D
  have h1 := tail_raise hp 1 (by decide) D
  have z : divided hp 0 (by decide) 0=1 := by simpa using divided_spec hp 0 (by decide) 0
  have u : divided hp 1 (by decide) 0=1 := by simpa using divided_spec hp 1 (by decide) 0
  simp only [D,z,u,map_one,mul_one,pow_zero,pow_one,one_mul] at h0 h1
  have eq : expR hp=1+const (p:(laurentRing p))*var p+const (p:(laurentRing p))^2*F := by
    apply Subtype.ext
    change tailSeries hp 0 _ _=1+C (p:(laurentRing p))*X+C (p:(laurentRing p))^2*tailSeries hp 2 _ _
    linear_combination -h0-C (p:(laurentRing p))*h1
  intro x
  rw [expAt,eq,map_add,map_add,map_mul,map_mul,map_pow,map_one,const_at,var_at]

theorem expAt_injective (hp : 5≤p) : Function.Injective (expAt (p:=p) hp) := by
  intro x y h
  obtain ⟨F,hF⟩ := expAt_quadratic (p:=p) hp
  rw [hF,hF] at h
  apply sub_eq_zero.mp
  apply int_torsion (p:ℤ) (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  apply extL; intro e
  let a := project e x
  let b := project e y
  let P := pol e F
  obtain ⟨t,ht⟩ := Polynomial.sub_dvd_eval_sub a b P
  have he := congrArg (project e) h
  simp only [map_add,map_one,map_pow,map_mul,map_natCast] at he
  change 1+(p:LaurentAt p e)*a+_ *P.eval a=1+_*b+_*P.eval b at he
  have nil : IsNilpotent ((p:LaurentAt p e)*t) := by
    refine ⟨e+1,?_⟩
    have hz : (p:Res p e)^(e+1)=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
    rw [mul_pow,←map_natCast (HahnSeries.C (Γ:=ℤ) (R:=Res p e)),←map_pow,hz,map_zero,zero_mul]
  rw [map_mul,map_intCast,Int.cast_natCast,map_sub,map_zero]
  change (p:LaurentAt p e)*(a-b)=0
  apply nil.isUnit_one_add.mul_right_cancel
  linear_combination he-(p:LaurentAt p e)^2*ht

end
end A372214.Taylor

-- B2RationalPairs

namespace A372214.Rational
open PowerSeries Polynomial
noncomputable section
variable {R T : Type*} [CommRing R] [CommRing T]
variable (c : R →+* T) (z : T)

def Represents (a : (PowerSeries R) × T) := ∃ P Q : Polynomial R, IsUnit (Q.eval₂ c z) ∧
  a.1*(Q:(PowerSeries R))=(P:(PowerSeries R)) ∧ a.2*Q.eval₂ c z=P.eval₂ c z

lemma polynomial_pair (P : Polynomial R) : Represents c z ((P:(PowerSeries R)),P.eval₂ c z) := by
  refine ⟨P,1,by simp,by simp,by simp⟩

def pairs : Subring ((PowerSeries R) × T) where
  carrier := {a | Represents c z a}
  zero_mem' := by change Represents c z (0,0); simpa using polynomial_pair c z (0:Polynomial R)
  one_mem' := by change Represents c z (1,1); simpa using polynomial_pair c z (1:Polynomial R)
  neg_mem' := by
    rintro a ⟨P,Q,hQ,h₁,h₂⟩
    exact ⟨-P,Q,hQ,by simpa using congrArg Neg.neg h₁,by simpa using congrArg Neg.neg h₂⟩
  add_mem' := by
    rintro a b ⟨P,Q,hQ,h₁,h₂⟩ ⟨S,V,hV,h₃,h₄⟩
    refine ⟨P*V+S*Q,Q*V,by simpa using hQ.mul hV,?_,?_⟩
    · push_cast
      change (a.1+b.1)*((Q:(PowerSeries R))*V)=_
      linear_combination (V:(PowerSeries R))*h₁+(Q:(PowerSeries R))*h₃
    · simp only [Prod.snd_add,eval₂_mul,eval₂_add]
      linear_combination V.eval₂ c z*h₂+Q.eval₂ c z*h₄
  mul_mem' := by
    rintro a b ⟨P,Q,hQ,h₁,h₂⟩ ⟨S,V,hV,h₃,h₄⟩
    refine ⟨P*S,Q*V,by simpa using hQ.mul hV,?_,?_⟩
    · push_cast
      change (a.1*b.1)*((Q:(PowerSeries R))*V)=_
      linear_combination b.1*(V:(PowerSeries R))*h₁+(P:(PowerSeries R))*h₃
    · simp only [Prod.snd_mul,eval₂_mul]
      linear_combination b.2*V.eval₂ c z*h₂+P.eval₂ c z*h₄

lemma unique (a b : pairs c z) (h : a.val.1=b.val.1) : a.val.2=b.val.2 := by
  obtain ⟨P,Q,hQ,h₁,h₂⟩ := a.property
  obtain ⟨S,V,hV,h₃,h₄⟩ := b.property
  have hpoly : P*V=S*Q := by
    apply Polynomial.coe_injective
    rw [Polynomial.coe_mul,Polynomial.coe_mul,←h₁,←h₃,h]; ring
  have he := congrArg (fun F : Polynomial R => F.eval₂ c z) hpoly
  simp only [eval₂_mul] at he
  apply (hQ.mul hV).mul_right_cancel
  linear_combination V.eval₂ c z*h₂ - Q.eval₂ c z*h₄ + he

def constants : R →+* pairs c z :=
  (RingHom.prod (PowerSeries.C (R:=R)) c).codRestrict _ (fun a => by
    change Represents c z (PowerSeries.C a,c a)
    simpa using polynomial_pair c z (Polynomial.C a))

def variablePair : pairs c z := ⟨(PowerSeries.X,z),by change Represents c z (PowerSeries.X,z); simpa using polynomial_pair c z (Polynomial.X (R:=R))⟩

end
end A372214.Rational

-- B2Specialize

namespace A372214.Primitive
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Rational
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma expPoly (hp : 5≤p) (e : ℕ) :
    ∃ P : Polynomial (Res p e), (P:PowerSeries (Res p e))=
      PowerSeries.map (PadicInt.toZModPow (e+1)) (smallExp hp (p:(ℤ_[p])) (dvd_refl _)) ∧
      P.map HahnSeries.C=pol e (expR hp) := by
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let E := smallExp hp (p:(ℤ_[p])) (dvd_refl _)
  let N := 4*(e+2)
  have he (n : ℕ) : expCoeff hp (p:(ℤ_[p])) (dvd_refl _) n=divided hp 0 (by decide) n := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial:(ℤ_[p]))≠0)
    exact (factorial_mul_coeff ..).trans (divided_spec hp 0 (by decide) n).symm
  have eq : ((trunc N (PowerSeries.map h E)):PowerSeries (Res p e))=PowerSeries.map h E := by
    ext n
    rw [Polynomial.coeff_coe,coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [coeff_map]; change 0=h (coeff n (mk _))
      rw [coeff_mk,he,divided_vanish hp 0 (by decide) e n (by dsimp [N] at hn; omega)]
  refine ⟨_,eq,?_⟩
  ext n : 1
  have hc := congrArg (coeff n) eq
  rw [Polynomial.coeff_coe,coeff_map] at hc
  rw [Polynomial.coeff_map,hc,pol_coeff,expR_series,coeff_map,coeff_scalar]

lemma fraction_pair (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (e : ℕ) :
    Represents HahnSeries.C (place e (branchZ hp))
      (expand a ha.ne' (P p e 1),project e (branchFraction hp a ha hap 1)) := by
  let N := numerator p e 1
  let Q := den p e
  let t := (Polynomial.X (R:=Res p e))^a
  let z := place e (branchZ hp)
  refine ⟨N.comp t,Q.comp t,?_,?_,?_⟩
  · simp only [Polynomial.eval₂_comp,Polynomial.eval₂_pow,Polynomial.eval₂_X,t,den,Q,Polynomial.eval₂_sub,
      Polynomial.eval₂_one]
    exact branch_den_unit hp a ha hap e (e+1)
  · have h := congrArg (expand a ha.ne') (fraction p e 1)
    have poly (P : Polynomial (Res p e)) : expand a ha.ne' (P:PowerSeries (Res p e))=(P.comp t:Polynomial (Res p e)) := by
      induction P using Polynomial.induction_on' with
      | add P S hP hS => simp only [Polynomial.coe_add,map_add,Polynomial.add_comp,hP,hS]
      | monomial n c => simp [Polynomial.monomial_comp,PowerSeries.monomial_eq_C_mul_X_pow,expand_C,←pow_mul,t]
    rw [←poly N,←poly Q]
    simpa only [Q,den,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_one,Polynomial.coe_X,map_mul] using h
  · simp only [Polynomial.eval₂_comp,t,Polynomial.eval₂_pow,Polynomial.eval₂_X,Q,den,Polynomial.eval₂_one,Polynomial.eval₂_sub]
    exact eval_mul_den p e 1 (HahnSeries.C (Γ:=ℤ)) (z^a) (branch_den_unit hp a ha hap e (e+1))

lemma g_specialization (hp : 5≤p) :
    let z := regular (branchZ hp)
    (1-z)^(2*p)*(1-z^(3*p))=expAt hp (polyG hp)*(1-z^p)^2*(1-z^3)^p := by
  intro z
  apply extL; intro e
  let c := HahnSeries.C (Γ:=ℤ) (R:=Res p e)
  let Z := project e z
  let t := variablePair c Z
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let f (a : ℕ) (ha : 0<a) (hap : a<p) : pairs c Z :=
    ⟨_,fraction_pair hp a ha hap e⟩
  let g := -2*f 1 (by decide) (by omega)+f 3 (by decide) (by omega)
  have hmapexp (F : (PowerSeries (ℤ_[p]))) : PowerSeries.map h (expand 3 (by decide) F)=expand 3 (by decide) (PowerSeries.map h F) := by
    ext n; simp only [coeff_map,coeff_expand]; split_ifs <;> simp
  have hG : g.val.1=PowerSeries.map h (freeG (p:=p)) := by
    change -2*expand 1 _ (P p e 1)+expand 3 _ (P p e 1)=_
    rw [expand_one_apply,freeG,map_add,map_mul,map_neg,map_ofNat,hmapexp,freeP_reduce]
  have hG' : g.val.2=project e (polyG hp) := by
    change -2*project e _+project e _=_
    rw [polyG,map_add,map_mul,map_intCast]; norm_num
  obtain ⟨P,hP,hP'⟩ := expPoly hp e
  let E := P.eval₂ (constants c Z) g
  let l := (RingHom.fst _ _).comp (pairs c Z).subtype
  let r := (RingHom.snd _ _).comp (pairs c Z).subtype
  have hl : l E=PowerSeries.map h (subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _))) := by
    have h0 : constantCoeff (freeG (p:=p))=0 := by
      rw [freeG,map_add,map_mul,freeP_zero,mul_zero,zero_add,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,coeff_zero_eq_constantCoeff_apply,freeP_zero]
    have hg0 : constantCoeff g.val.1=0 := by
      rw [hG,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero]
    have hm : PowerSeries.map h (subst freeG (smallExp hp (p:(ℤ_[p])) (dvd_refl _)))=
        subst g.val.1 (P:PowerSeries (Res p e)) := by
      rw [hG,hP]
      exact PowerSeries.map_subst (h:=h) (HasSubst.of_constantCoeff_zero' h0) _
    rw [hm,subst_coe (HasSubst.of_constantCoeff_zero' hg0)]
    change l (P.eval₂ _ _)=P.eval₂ PowerSeries.C _
    rw [Polynomial.hom_eval₂]; rfl
  have hr : r E=project e (expAt hp (polyG hp)) := by
    change r (P.eval₂ _ _)=Polynomial.eval _ (pol e (expR hp))
    rw [←hP',Polynomial.eval_map,Polynomial.hom_eval₂]
    change P.eval₂ c g.val.2=P.eval₂ c _
    rw [hG']
  have hf := congrArg (PowerSeries.map h) (free_ratio (p:=p) hp)
  simp only [map_mul,map_pow,map_sub,map_one,PowerSeries.map_X,←hl] at hf
  let U := (1-t)^(2*p)*(1-t^(3*p))
  let V := E*(1-t^p)^2*(1-t^3)^p
  have hfst : l U=l V := by
    simpa only [U,V,map_mul,map_pow,map_sub,map_one,show l t=X from rfl] using hf
  have he : r U=r V := unique c Z U V hfst
  simp only [U,V,map_mul,map_pow,map_sub,map_one,show r t=Z from rfl] at he
  rw [hr] at he
  simpa only [map_mul,map_pow,map_sub,map_one] using he


lemma exp_regular (hp : 5≤p) (L : (PowerSeries (ℤ_[p]))) (h0 : constantCoeff L=0) :
    expAt hp (regular L)=regular (subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _))) := by
  apply extL; intro e
  obtain ⟨P,hP,hP'⟩ := expPoly hp e
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let S := PowerSeries.map h L
  have hS : constantCoeff S=0 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero]
  have he : PowerSeries.map h (subst L (smallExp hp (p:(ℤ_[p])) (dvd_refl _)))=subst S (P:PowerSeries (Res p e)) := by
    rw [hP]; exact PowerSeries.map_subst (h:=h) (HasSubst.of_constantCoeff_zero' h0) _
  change (pol e (expR hp)).eval (place e L)=HahnSeries.ofPowerSeries ℤ _ (PowerSeries.map h _)
  rw [←hP',Polynomial.eval_map,he,subst_coe (HasSubst.of_constantCoeff_zero' hS)]
  change _=HahnSeries.ofPowerSeries ℤ _ (P.eval₂ PowerSeries.C S)
  rw [Polynomial.hom_eval₂]
  congr 1
  ext a : 1
  exact (HahnSeries.ofPowerSeries_C (Γ:=ℤ) a).symm

end
end A372214.Primitive

-- B2Cartier

namespace A372214.Cartier
open PowerSeries Finset A372214.Framing A372214.Cyclotomic
noncomputable section
variable {R : Type*} [CommRing R]

def cut (p : ℕ) (F : PowerSeries R) := mk fun n => coeff (p*n) F

@[simp] lemma coeff_cut (p n : ℕ) (F : PowerSeries R) : coeff n (cut p F)=coeff (p*n) F := coeff_mk ..

theorem coeff_p_mul_expand_mul {R : Type*} [CommRing R] (A B : R⟦X⟧) (N : ℕ) :
    ∀ (p : ℕ) (hp : p ≠ 0), coeff (p * N) (expand p hp A * B) =
      ∑ x ∈ antidiagonal N, coeff x.1 A * coeff (p * x.2) B := by
  intro p hp
  rw [coeff_mul]
  let f : ℕ × ℕ → R := fun x => coeff x.1 (expand p hp A) * coeff x.2 B
  have hzero : ∀ x ∈ antidiagonal (p * N),
      x ∉ (antidiagonal N).image (fun y => (p * y.1, p * y.2)) → f x = 0 := by
    intro x hx hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    dsimp only [f]
    rw [coeff_expand]
    split_ifs with hdiv
    · exfalso; apply hnot
      rw [Finset.mem_image]
      obtain ⟨a, ha⟩ := hdiv
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      have ha_le : p * a ≤ p * N := by omega
      have haN : a ≤ N := Nat.le_of_mul_le_mul_left ha_le hp0
      have hb' : x.2 = p * (N - a) := by
        rw [Nat.mul_sub_left_distrib]; omega
      refine ⟨(a, N - a), ?_, by ext <;> simp [ha, hb']⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · ring
  rw [← Finset.sum_subset (fun y hy => ?_) hzero]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f]
      rw [coeff_expand]
      rw [if_pos (dvd_mul_right p y.1), Nat.mul_div_cancel_left y.1 (Nat.pos_of_ne_zero hp)]
    · intro x _ y _ hxy
      have h1 : p * x.1 = p * y.1 := congrArg Prod.fst hxy
      have h2 : p * x.2 = p * y.2 := congrArg Prod.snd hxy
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      exact Prod.ext (Nat.mul_left_cancel hp0 h1) (Nat.mul_left_cancel hp0 h2)
  · rw [Finset.mem_image] at hy
    obtain ⟨y, hy', rfl⟩ := hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy' ⊢
    calc p * y.1 + p * y.2 = p * (y.1 + y.2) := by ring
      _ = p * N := by rw [hy']


lemma cut_mul (p : ℕ) (hp : p≠0) (F G : PowerSeries R) :
    cut p (expand p hp F*G)=F*cut p G := by
  ext k
  rw [coeff_cut,coeff_p_mul_expand_mul,coeff_mul]
  simp only [coeff_cut]

lemma cut_theta (p : ℕ) (F : PowerSeries R) :
    cut p (theta F)=C (p:R)*theta (cut p F) := by
  ext n
  simp only [coeff_C_mul,coeff_theta,coeff_cut,Nat.cast_mul]; ring

lemma cut_sub (p : ℕ) (F G : PowerSeries R) : cut p (F-G)=cut p F-cut p G := by ext; simp
lemma cut_C_mul (p : ℕ) (c : R) (F : PowerSeries R) : cut p (C c*F)=C c*cut p F := by ext; simp

theorem second_to_cartier {p : ℕ} (hp : p≠0) {c : R} {L b A V : PowerSeries R}
    (hv : theta V=C c*L^2-expand p hp b*A) :
    C (p:R)*theta (cut p V)=C c*cut p (L^2)-b*cut p A := by
  rw [←cut_theta,hv,cut_sub,cut_C_mul,cut_mul]

end
end A372214.Cartier

