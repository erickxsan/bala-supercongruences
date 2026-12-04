import Primitives

-- B2Defect

namespace A372214.Cartier
open PowerSeries A372214.Primitive A372214.Framing A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def obstruction (c : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) : (PowerSeries (ℤ_[p])) :=
  (1-b)*cut p A + C c*cut p ((theta A)^2)

theorem cubic_defect (hp : 5≤p) (c : (ℤ_[p])) (hc2 : 2*c=1) (U : (PowerSeries (ℤ_[p]))ˣ)
    (b A : (PowerSeries (ℤ_[p]))) (hu : HasLD U b) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1) (M : ℕ) :
    ∃ t : (ℤ_[p]), coeff (p*M) ((U:(PowerSeries (ℤ_[p])))^(p*M))-coeff M ((U:(PowerSeries (ℤ_[p])))^M) =
      ((p*M:ℕ):(ℤ_[p]))^2*coeff M ((U:(PowerSeries (ℤ_[p])))^M*obstruction c b A) + ((p*M:ℕ):(ℤ_[p]))^3*t := by
  let n := p*M
  let N : (ℤ_[p]) := n
  have hN : (p:(ℤ_[p]))∣N := by dsimp [N,n]; simp
  let L := theta A
  have hl0 : constantCoeff L=0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [L]
  let ht : HasSubst L := HasSubst.of_constantCoeff_zero hl0
  let S := subst L (smallExp hp N hN)
  have hs0 : constantCoeff S=1 := by rw [cc_subst_eq hl0]; simp [smallExp,expCoeff,←coeff_zero_eq_constantCoeff_apply]
  let sU := (isUnit_iff_constantCoeff.mpr (hs0 ▸ isUnit_one) : IsUnit S).unit
  have hs : HasLD sU (C N*theta L) := exp_subst_ld hp N hN L hl0
  let P := (exU p (Fact.out : p.Prime).ne_zero U)^M
  have hP : HasLD P (C N*expand p (Fact.out : p.Prime).ne_zero b) := by
    have := (hu.expand p (Fact.out : p.Prime).ne_zero).pow M
    convert this using 1
    simp [N,n]; ring
  have big : U^n=P*sU := by
    apply ld_unique (hu.pow n) ((hP.mul hs).congr ?_)
    · simp only [Units.val_pow_eq_pow_val,Units.val_mul,map_mul,map_pow,hc,one_pow]
      change _ = constantCoeff ((expand p (Fact.out : p.Prime).ne_zero (U:(PowerSeries (ℤ_[p]))))^M) * constantCoeff S
      rw [map_pow]
      rw [hs0,←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,
        coeff_zero_eq_constantCoeff_apply,hc,one_pow,one_mul]
    · change C N*_+C N*theta (theta A)=_
      rw [ha]
      simp [N]; ring
  have eq : (U:(PowerSeries (ℤ_[p])))^n = (P:(PowerSeries (ℤ_[p])))*S := congrArg Units.val big
  have extP : (P:(PowerSeries (ℤ_[p])))=expand p (Fact.out : p.Prime).ne_zero ((U:(PowerSeries (ℤ_[p])))^M) := by
    simp [P]
  have hpcoeff : coeff n (P:(PowerSeries (ℤ_[p])))=coeff M ((U:(PowerSeries (ℤ_[p])))^M) := by
    rw [extP,coeff_expand,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

  obtain ⟨Tail,hh⟩ := cubic_expansion hp N hN c hc2
  have he : S=1+C N*L+C (N^2*c)*L^2+C (N^3)*subst L Tail := by
    dsimp only [S]
    rw [hh,←coe_substAlgHom ht]
    simp only [map_add,map_mul,map_pow,map_one,substAlgHom_X,coe_substAlgHom,subst_const ht]
  let V := (U:(PowerSeries (ℤ_[p])))^M
  have cutprod (D : (PowerSeries (ℤ_[p]))) : coeff n ((P:(PowerSeries (ℤ_[p])))*D)=coeff M (V*cut p D) := by
    rw [extP,←cut_mul p (Fact.out : p.Prime).ne_zero,coeff_cut]
  have parts := congrArg (coeff n) (theta_mul (P:(PowerSeries (ℤ_[p]))) A)
  have hpder : theta (P:(PowerSeries (ℤ_[p])))=C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p]))) := hP
  rw [hpder,coeff_theta,map_add,
    show C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A=
      C N*((P:(PowerSeries (ℤ_[p])))*expand p (Fact.out : p.Prime).ne_zero b*A) by ring, coeff_C_mul,
    mul_assoc (P:(PowerSeries (ℤ_[p]))),cutprod,cutprod,cut_mul,cutprod] at parts
  change N*_=N*_+coeff M (V*cut p L) at parts
  refine ⟨coeff n ((P:(PowerSeries (ℤ_[p])))*subst L Tail),?_⟩
  change coeff n ((U:(PowerSeries (ℤ_[p])))^n)-coeff M V=N^2*coeff M (V*obstruction c b A)+N^3*_
  rw [eq,he,←hpcoeff]
  rw [show (P:(PowerSeries (ℤ_[p])))*(1+C N*L+C (N^2*c)*L^2+C (N^3)*subst L Tail) =
    (P:(PowerSeries (ℤ_[p])))+C N*((P:(PowerSeries (ℤ_[p])))*L)+C (N^2*c)*((P:(PowerSeries (ℤ_[p])))*L^2)+C (N^3)*((P:(PowerSeries (ℤ_[p])))*subst L Tail) by ring]
  simp only [map_add,coeff_C_mul]
  rw [cutprod,cutprod]
  have hj : V*obstruction c b A=V*cut p A-V*(b*cut p A)+C c*(V*cut p (L^2)) := by
    unfold obstruction
    dsimp only [L]
    ring
  rw [hj,map_add,map_sub,coeff_C_mul]
  linear_combination -N*parts

end
end A372214.Cartier

-- B2Criterion

namespace A372214.Cartier
open PowerSeries A372214.Cyclotomic A372214.Framing
noncomputable section

variable {R : Type*} [CommRing R]

def Integrable (p : ℕ) (J : (PowerSeries R)) : Prop := ∃ B : (PowerSeries R), J=C (p:R)*theta B

lemma integrable_iff_coeff (p : ℕ) (J : (PowerSeries R)) :
    Integrable p J ↔ ∀ M : ℕ, ((p*M:ℕ):R) ∣ coeff M J := by
  constructor
  · rintro ⟨B,rfl⟩ M
    exact ⟨coeff M B,by simp only [coeff_C_mul,coeff_theta,Nat.cast_mul]; ring⟩
  · intro h
    refine ⟨mk fun M => (h M).choose,?_⟩
    ext k
    rw [coeff_C_mul,coeff_theta,coeff_mk,←mul_assoc,←Nat.cast_mul]
    exact (h k).choose_spec

lemma theta_into {U : (PowerSeries R)ˣ} {b : (PowerSeries R)} (hU : HasLD U b) (F : (PowerSeries R)) :
    theta (into U F) = into U (theta F)*(1-b) := by
  have hh := congrArg theta (param_mul U)
  rw [theta_mul,hU,theta_X,←param_mul U] at hh
  have hp : theta (param U)=param U*(1-b) := by
    apply U.isUnit.mul_right_cancel
    linear_combination hh
  let ht := HasSubst.of_constantCoeff_zero' (param_zero U)
  rw [theta_deriv F,map_mul,into_X,theta_deriv,into,Framing.sub_apply,derivative_subst ht]
  simp only [Framing.sub_apply]
  rw [theta_deriv] at hp
  linear_combination subst (param U) (derivative R F)*hp

lemma integrable_into (p : ℕ) {U : (PowerSeries R)ˣ} {b : (PowerSeries R)} (hU : HasLD U b)
    (hjac : IsUnit (1-b)) (J : (PowerSeries R)) :
    Integrable p (into U J*(1-b)) ↔ Integrable p J := by
  have hc : into U (C (p:R))= C (p:R) := by rw [into,Framing.sub_apply]; exact subst_C _
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨out U B,into_inj U (hjac.mul_right_cancel ?_)⟩
    rw [map_mul,hc,mul_assoc,←theta_into hU,into_out,hB]
  · rintro ⟨B,rfl⟩
    exact ⟨into U B,by rw [map_mul,hc,mul_assoc,theta_into hU]⟩

lemma weighted_criterion [IsDomain R] [CharZero R] (p : ℕ) (U : (PowerSeries R)ˣ) (J : (PowerSeries R)) :
    Integrable p J ↔ ∀ M : ℕ, ((p*M:ℕ):R)∣coeff M ((U:(PowerSeries R))^M*J) := by
  let b := ld U
  have hcc : constantCoeff b=0 := by
    dsimp only [b,ld]; rw [map_mul,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp
  let D := (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1-b)) by simp [hcc])).unit
  let W := out U (J*↑D⁻¹)
  have hw : into U W*(1-b)=J := by
    change into U (out U _)*(D:(PowerSeries R))=J
    rw [into_out,mul_assoc,D.inv_mul,mul_one]
  have he (M : ℕ) : coeff M W=coeff M ((U:(PowerSeries R))^M*J) := by
    rw [←substitute_coeff U b (param U) W M (has_ld U) (param_zero U) hcc (param_mul U)]
    rw [←Framing.sub_apply _ (param_zero U)]
    change coeff M (into U W*((U:(PowerSeries R))^M*(1-b)))=_
    rw [←hw]; ring_nf
  rw [←hw,integrable_into p (has_ld U) D.isUnit,integrable_iff_coeff]
  simp only [he,hw]

variable {p : ℕ} [Fact p.Prime]

theorem criterion (hp : 5≤p) (c : (ℤ_[p])) (hc2 : 2*c=1) (U : (PowerSeries (ℤ_[p]))ˣ)
    (b A : PowerSeries (ℤ_[p])) (hu : HasLD U b) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hc : constantCoeff (U:PowerSeries (ℤ_[p]))=1) (hA : constantCoeff A=0) :
    Integrable p (obstruction c b A) ↔ ∀ M : ℕ, 0<M →
      ((p*M:ℕ):(ℤ_[p]))^3 ∣ coeff (p*M) ((U:PowerSeries (ℤ_[p]))^(p*M))-coeff M ((U:PowerSeries (ℤ_[p]))^M) := by
  rw [weighted_criterion p U]
  have eq := cubic_defect hp c hc2 U b A hu ha hc
  constructor
  · intro h M _
    obtain ⟨w,hw⟩ := h M
    obtain ⟨t,ht⟩ := eq M
    exact ⟨w+t,by rw [ht,hw]; ring⟩
  · intro h M
    cases M with
    | zero =>
      simp only [Nat.mul_zero,Nat.cast_zero,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,zero_dvd_iff]
      have hc0 (F : PowerSeries (ℤ_[p])) : constantCoeff (cut p F)=constantCoeff F := by
        simp only [←coeff_zero_eq_constantCoeff_apply,coeff_cut,Nat.mul_zero]
      simp [obstruction,hc0,hA,show constantCoeff (theta A)=0 by rw [←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp]
    | succ M =>
      obtain ⟨w,hw⟩ := h (M+1) (by omega)
      obtain ⟨t,ht⟩ := eq (M+1)
      refine ⟨w-t,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (Nat.succ_ne_zero M))) :
        ((p*(M+1):ℕ):(ℤ_[p]))^2≠0)
      linear_combination hw-ht

end
end A372214.Cartier

-- B2Transport

namespace A372214.Cartier
open PowerSeries A372214.Framing A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma scaled_obstruction (a c : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) :
    obstruction c (C a*b) (C a*A)=
      C a*cut p A+C (a^2)*(C c*cut p ((theta A)^2)-b*cut p A) := by
  unfold obstruction
  rw [theta_mul,theta_C,zero_mul,zero_add,mul_pow,←map_pow,cut_C_mul,cut_C_mul]
  rw [map_pow]
  ring

lemma integrable_sub {F G : (PowerSeries (ℤ_[p]))} (hF : Integrable p F) (hG : Integrable p G) :
    Integrable p (F-G) := by
  obtain ⟨A,rfl⟩ := hF
  obtain ⟨B,rfl⟩ := hG
  exact ⟨A-B,by rw [theta_sub,mul_sub]⟩

lemma integrable_scale {F : (PowerSeries (ℤ_[p]))} (a : (ℤ_[p])) (hF : Integrable p F) : Integrable p (C a*F) := by
  obtain ⟨A,rfl⟩ := hF
  exact ⟨C a*A,by rw [theta_mul,theta_C,zero_mul,zero_add]; ring⟩

lemma transfer_coeff (W : (PowerSeries (ℤ_[p]))ˣ) (b : (PowerSeries (ℤ_[p]))) (hb : HasLD W b) (hb0 : constantCoeff b=0)
    (a : ℤ) (F : (PowerSeries (ℤ_[p]))) (M : ℕ) :
    coeff M ((((framed W)^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M*F) =
      coeff M ((((W^(a+1):(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M)*(into W F*(1-b))) := by
  rw [←substitute_coeff W b _ _ M hb (param_zero W) hb0 (param_mul W),←Framing.sub_apply _ (param_zero W)]
  change coeff M (into W _*_) = _
  have hw : into W (((framed W)^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=((W^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))) := by
    unfold framed
    rw [←map_zpow]
    change into W ((out W) ((W^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))))=_
    exact into_out W _
  rw [map_mul (into W),map_pow (into W),hw,zpow_add,zpow_one,Units.val_mul,mul_pow]
  ring_nf

lemma transfer_numbers (W : (PowerSeries (ℤ_[p]))ˣ) (b : (PowerSeries (ℤ_[p]))) (hb : HasLD W b) (hb0 : constantCoeff b=0)
    (a : ℤ) (M : ℕ) (hm : 0<M) :
    ((a+1:ℤ):(ℤ_[p]))*coeff M ((((framed W)^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) =
    (a:(ℤ_[p]))*coeff M (((W^(a+1):(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) := by
  have h := transfer_coeff W b hb hb0 a 1 M
  simp only [map_one,mul_one,one_mul,mul_sub,map_sub] at h
  have d := congrArg (coeff M) (((hb.zpow (a+1)).pow M) : HasLD _ _)
  let V : (PowerSeries (ℤ_[p])) := (((W^(a+1):(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M)
  change coeff M (theta V)=coeff M ((M:(PowerSeries (ℤ_[p])))*(((a+1:ℤ):(PowerSeries (ℤ_[p])))*b)*V) at d
  rw [show (M:(PowerSeries (ℤ_[p])))*(((a+1:ℤ):(PowerSeries (ℤ_[p])))*b)*V=C (M:(ℤ_[p]))*(C ((a+1:ℤ):(ℤ_[p]))*(V*b)) by rw [map_natCast,map_intCast]; ring,
    coeff_C_mul,coeff_C_mul,coeff_theta] at d
  have dd := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') d
  rw [h]
  change ((a+1:ℤ):(ℤ_[p]))*(coeff M V-coeff M (V*b))=_
  push_cast at dd ⊢
  linear_combination dd

def pureQ (c : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) := C c*cut p ((theta A)^2)-b*cut p A

lemma transport_pair (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (W : (PowerSeries (ℤ_[p]))ˣ) (hw : constantCoeff (W:(PowerSeries (ℤ_[p])))=1)
    (a : ℤ) (b B A D : (PowerSeries (ℤ_[p]))) (hb : HasLD W b) (hB : HasLD (framed W) B)
    (hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hD : theta (theta D)=B-expand p (Fact.out : p.Prime).ne_zero B)
    (hAz : constantCoeff A=0) (hDz : constantCoeff D=0) :
    Integrable p (C ((a+1:ℤ):(ℤ_[p]))*into W (obstruction c (C (a:(ℤ_[p]))*B) (C (a:(ℤ_[p]))*D))*(1-b) -
      C (a:(ℤ_[p]))*obstruction c (C ((a+1:ℤ):(ℤ_[p]))*b) (C ((a+1:ℤ):(ℤ_[p]))*A)) := by
  let U := framed W
  let k := a+1
  have hz : constantCoeff b=0 := by rw [ld_unique_value _ hb,cc_ld]
  have hpow (V : (PowerSeries (ℤ_[p]))ˣ) (h : constantCoeff (V:(PowerSeries (ℤ_[p])))=1) (n : ℤ) : constantCoeff ((V^n:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by
    have eq : Units.map constantCoeff.toMonoidHom V=1 := Units.ext h
    change ((Units.map constantCoeff.toMonoidHom (V^n)) : (ℤ_[p]))=1
    rw [map_zpow,eq,one_zpow]; rfl
  have scaled (n:ℤ) (v A : (PowerSeries (ℤ_[p]))) (h : theta (theta A)=v-expand p (Fact.out : p.Prime).ne_zero v) :
      theta (theta (C (n:(ℤ_[p]))*A))=C (n:(ℤ_[p]))*v-expand p (Fact.out : p.Prime).ne_zero (C (n:(ℤ_[p]))*v) := by
    simp only [theta_mul,theta_C,zero_mul,zero_add,h,map_mul,expand_C,mul_sub]
  let J := obstruction c (C (a:(ℤ_[p]))*B) (C (a:(ℤ_[p]))*D)
  let H := obstruction c (C (k:(ℤ_[p]))*b) (C (k:(ℤ_[p]))*A)
  have ex := cubic_defect hp c hc (U^a) _ _ (by simpa only [map_intCast] using hB.zpow a)
    (scaled a B D hD) (hpow _ (by rw [framed_cc,hw]) a)
  have es := cubic_defect hp c hc (W^k) _ _ (by simpa only [map_intCast] using hb.zpow k)
    (scaled k b A hA) (hpow _ hw k)
  rw [weighted_criterion p (W^k)]
  intro M
  cases M with
  | zero =>
    have cz (T : (PowerSeries (ℤ_[p]))) : constantCoeff (cut p T)=constantCoeff T := by simp only [←coeff_zero_eq_constantCoeff_apply,coeff_cut,Nat.mul_zero]
    have o (r:(ℤ_[p])) (v T:(PowerSeries (ℤ_[p]))) (h : constantCoeff T=0) : constantCoeff (obstruction c (C r*v) (C r*T))=0 := by
      simp [obstruction,cz,h,show constantCoeff (theta (C r*T))=0 by rw [←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp]
    simp only [Nat.cast_zero,zero_dvd_iff,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply,map_sub,map_mul,into,Framing.sub_apply,cc_subst_eq (param_zero W),o _ _ A hAz,o _ _ D hDz,mul_zero,zero_mul,sub_zero]
  | succ m =>
    let M := m+1
    let N : (ℤ_[p]) := ((p*M:ℕ):(ℤ_[p]))
    obtain ⟨tx,hx⟩ := ex M
    obtain ⟨ts,hs⟩ := es M
    have hhi := transfer_numbers W b hb hz a (p*M) (Nat.mul_pos (Fact.out : p.Prime).pos (by omega))
    have hlo := transfer_numbers W b hb hz a M (by omega)
    have hmain := transfer_coeff W b hb hz a J M
    let V : (PowerSeries (ℤ_[p])) := ((W^k:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M
    change _=N^2*coeff M ((((U^a:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M)*J)+N^3*tx at hx
    change _=N^2*coeff M (V*H)+N^3*ts at hs
    rw [hmain] at hx
    change N∣coeff M (V*(C (k:(ℤ_[p]))*into W J*(1-b)-C (a:(ℤ_[p]))*H))
    rw [show V*(C (k:(ℤ_[p]))*into W J*(1-b)-C (a:(ℤ_[p]))*H)=
      C (k:(ℤ_[p]))*(V*(into W J*(1-b)))-C (a:(ℤ_[p]))*(V*H) by ring,map_sub,coeff_C_mul,coeff_C_mul]
    refine ⟨(a:(ℤ_[p]))*ts-(k:(ℤ_[p]))*tx,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 (show N≠0 from Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Fact.out : p.Prime).ne_zero (by omega))))
    change _=N^2*coeff M (V*(into W J*(1-b)))+_ at hx
    change (k:(ℤ_[p]))*_=_ at hhi hlo
    dsimp only [U,k,V] at *
    linear_combination -(↑(a+1):(ℤ_[p]))*hx + (a:(ℤ_[p]))*hs + hhi-hlo


lemma integrable_add {F G : (PowerSeries (ℤ_[p]))} (hF : Integrable p F) (hG : Integrable p G) :
    Integrable p (F+G) := by
  obtain ⟨A,rfl⟩ := hF
  obtain ⟨B,rfl⟩ := hG
  exact ⟨A+B,by rw [theta_add,mul_add]⟩

theorem transport_pure (hp : 5≤p) (c : (ℤ_[p])) (hc : 2*c=1) (W : (PowerSeries (ℤ_[p]))ˣ)
    (hw : constantCoeff (W:(PowerSeries (ℤ_[p])))=1) (b B A D : (PowerSeries (ℤ_[p])))
    (hb : HasLD W b) (hB : HasLD (framed W) B)
    (hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hD : theta (theta D)=B-expand p (Fact.out : p.Prime).ne_zero B)
    (hAz : constantCoeff A=0) (hDz : constantCoeff D=0) :
    Integrable p (pureQ c b A) → Integrable p (pureQ c B D) := by
  intro hs
  have h (a : ℤ) := transport_pair hp c hc W hw a b B A D hb hB hA hD hAz hDz
  have hd := integrable_sub (h 1) (h (-2))
  have scaleC (t : (ℤ_[p])) : into W (C t)=C t := by
    rw [into,Framing.sub_apply,subst_C]
    rfl
  simp only [scaled_obstruction,map_add (into W),map_mul (into W),scaleC] at hd
  norm_num only [Int.reduceAdd,Int.cast_ofNat,Int.cast_neg,Int.cast_one,one_pow,neg_sq,
    map_pow,map_neg,map_one,map_ofNat] at hd
  let Q := into W (pureQ c B D)*(1-b)-pureQ c b A
  have h6 : Integrable p (C (6:(ℤ_[p]))*Q) := by
    convert hd using 1
    dsimp only [Q,pureQ]
    rw [map_ofNat]
    ring
  have h2 : IsUnit (2:(ℤ_[p])) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)
  have h3 : IsUnit (3:(ℤ_[p])) := by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega)
  let u := (h2.mul h3).unit
  have hu : (u:(ℤ_[p]))=6 := by change (2:(ℤ_[p]))*3=6; norm_num
  have hd' := integrable_scale (↑u⁻¹:(ℤ_[p])) h6
  rw [←mul_assoc,←map_mul,←hu,u.inv_mul,map_one,one_mul] at hd'
  have hj : IsUnit (1-b) := isUnit_iff_constantCoeff.mpr (by simp [ld_unique_value _ hb,cc_ld])
  apply (integrable_into p hb hj _).mp
  simpa only [Q,sub_add_cancel] using integrable_add hd' hs

end
end A372214.Cartier

