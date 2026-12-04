import Cartier

-- B2Explicit

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Framing A372214.Cartier PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def half (hp : 5≤p) : (ℤ_[p]) := ↑(padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)).unit⁻¹
lemma half_spec (hp : 5≤p) : (2:(ℤ_[p]))*half hp=1 :=
  (padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)).unit.mul_inv

def S₂ (hp : 5≤p) (L : (PowerSeries (ℤ_[p]))) := term hp 2 (by decide) (branchD hp (half hp)) (-regular L)
def S₃ (hp : 5≤p) (L : (PowerSeries (ℤ_[p]))) := term hp 3 (by decide) (branchD hp (half hp)) (-regular L)

theorem symmetric_primitives (hp : 5≤p) :
    ∃ b L A V : (PowerSeries (ℤ_[p])),
      theta (branchZ hp)=b*branchZ hp ∧
      theta L=b-expand p (Fact.out : p.Prime).ne_zero b ∧
      PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) L=defect hp ∧
      constantCoeff A=0 ∧ theta A=L ∧
      PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) A=canonical hp ∧
      regular A=formulaA hp (regular L) (S₂ hp L) ∧
      regular V=formulaV hp (half hp) (regular L) (S₃ hp L) ∧
      theta V=C (half hp)*L^2-expand p (Fact.out : p.Prime).ne_zero b*A ∧
      C (p:(ℤ_[p]))*theta (cut p V)=pureQ (half hp) b A := by
  obtain ⟨b,D,hb,hD⟩ := bounded_branch (p:=p) hp
  let L := theta D
  have hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b := hD
  have hl : constantCoeff L=0 := by rw [←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp
  have hlog : PowerSeries.map (algebraMap (ℤ_[p]) ℚ_[p]) L=defect hp := by
    rw [←defect_of_bounded hp D b hb hD]
    ext n; simp only [L,coeff_theta,coeff_map,map_mul,map_natCast]
  let c := half (p:=p) hp
  have hc : 2*c=1 := half_spec hp
  let ds := branchD hp c
  have rates := branch_rates hp b hb c hc
  have ht := close_path hp c hc (-regular L) (endpoint hp b L hb hL hl)
  have tails := tail_identities hp ds (regular L) (regular b) (polyG hp) c hc rates.1 ht
  let a := formulaA hp (regular L) (S₂ hp L)
  let v := formulaV hp c (regular L) (S₃ hp L)
  obtain ⟨ha,hv⟩ := primitive_derivatives hp c hc (regular L) (S₂ hp L) (S₃ hp L) (ds 0) b hb rates.2 tails.1 tails.2
  have hz : constantCoeff (regularPart a.property)=0 := formula_zero hp b L hb hL hl c hc
  obtain ⟨ar,aq⟩ := identify_regular hp a L hlog ha hz
  let A := regularPart a.property
  have hA : theta A=L := by
    apply regular_inj; rw [←euler_regular,show regular A=a from ar.symm]; exact ha
  let rhs := C c*L^2-expand p (Fact.out : p.Prime).ne_zero b*A
  have hR : diff v=regular rhs := by
    change diff v=regular (C c*L^2-_ * A)
    change diff v=scalar c*regular L^2-a*(regular b-diff (regular L)) at hv
    rw [show diff (regular L)=regular (theta L) from euler_regular L,hL,map_sub,sub_sub_cancel,ar] at hv
    simp only [map_sub,map_mul,map_pow]
    change _=scalar c*regular L^2-regular _*regular A
    rw [mul_comm (regular _) (regular A)]
    exact hv
  let V := regularPart v.property
  have vr : v=regular V := regular_of_derivative v rhs hR
  have hV : theta V=rhs := by
    apply regular_inj; rw [←euler_regular,←vr]; exact hR
  refine ⟨b,L,A,V,hb,hL,hlog,hz,hA,aq,ar.symm,vr.symm,hV,?_⟩
  unfold pureQ
  rw [hA]
  exact second_to_cartier (Fact.out : p.Prime).ne_zero hV

end
end A372214.Primitive

-- B2

namespace A372214.Primitive
open A372214.Cyclotomic A372214.Framing A372214.Cartier PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

/-- The original coordinate is X=s/√z. -/
def branchX (hp : 5≤p) : (PowerSeries (ℤ_[p])) := out (rootUnit hp) (branchZ hp)

lemma branchX_square (hp : 5≤p) : branchX hp=(framed (rootUnit hp):(PowerSeries (ℤ_[p])))^2 := by
  rw [branchX,←root_sq,map_pow,val_framed]

theorem branchX_equation (hp : 5≤p) : X*((branchX hp)^2+branchX hp+1)=branchX hp-1 := by
  let W := rootUnit (p:=p) hp
  let z := branchZ (p:=p) hp
  apply into_inj (rootUnit hp)
  simp only [branchX,map_mul,map_add,map_pow,map_sub,map_one,into_X,into_out]
  apply W.isUnit.mul_right_cancel
  have hh : X*(z^2+z+1)=(z-1)*(W:(PowerSeries (ℤ_[p]))) := Symmetric.branch _ _
  change param W*(z^2+z+1)*(W:(PowerSeries (ℤ_[p])))=(z-1)*(W:(PowerSeries (ℤ_[p])))
  rw [←hh,←param_mul W]; ring

lemma scaled_pure (c a : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) :
    pureQ c (C a*b) (C a*A)=C (a^2)*pureQ c b A := by
  unfold pureQ
  rw [theta_mul,theta_C,zero_mul,zero_add,mul_pow,←map_pow,cut_C_mul,cut_C_mul,map_pow]
  ring

lemma scaled_theta (a : (ℤ_[p])) (b A : (PowerSeries (ℤ_[p]))) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b) :
    theta (theta (C a*A))=C a*b-expand p (Fact.out : p.Prime).ne_zero (C a*b) := by
  simp only [theta_mul,theta_C,zero_mul,zero_add,ha,map_mul,expand_C,mul_sub]

/-- Transport of the pure quadratic obstruction to the actual branch in X. -/
theorem X_cartier (hp : 5≤p) :
    ∃ b A V : (PowerSeries (ℤ_[p])), theta (branchX hp)=b*branchX hp ∧
      constantCoeff A=0 ∧ theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b ∧
      C (p:(ℤ_[p]))*theta V=pureQ (half hp) b A := by
  obtain ⟨b,L,A,V,hb,hL,_,hAz,hA,_,_,_,_,hV⟩ := symmetric_primitives (p:=p) hp
  let W := rootUnit (p:=p) hp
  let c := half (p:=p) hp
  let bW := C c*b
  let AW := C c*A
  have hc : 2*c=1 := half_spec hp
  have hs : Integrable p (pureQ c b A) := ⟨cut p V,hV.symm⟩
  have hQ : Integrable p (pureQ c bW AW) := by
    rw [show pureQ c bW AW=_ from scaled_pure c c b A]
    exact integrable_scale _ hs
  have hθ : theta (theta AW)=bW-expand p (Fact.out : p.Prime).ne_zero bW :=
    scaled_theta c b A (by rw [hA,hL])
  have hw : HasLD W bW := by
    have hh := hb
    rw [←root_sq,show (rootUnit hp:(PowerSeries (ℤ_[p])))^2=(W:(PowerSeries (ℤ_[p])))*(W:(PowerSeries (ℤ_[p]))) by rw [pow_two],theta_mul] at hh
    have hC := congrArg C hc
    simp only [map_mul,map_one,map_ofNat] at hC
    change theta (W:(PowerSeries (ℤ_[p])))=bW*(W:(PowerSeries (ℤ_[p])))
    apply W.isUnit.mul_right_cancel
    dsimp only [bW]
    linear_combination C c*hh-theta (W:(PowerSeries (ℤ_[p])))*(W:(PowerSeries (ℤ_[p])))*hC
  have hAW : constantCoeff AW=0 := by simp [AW,hAz]
  have hbd : Bounded W := ⟨bW,AW,hw,hθ⟩
  obtain ⟨B,D,hB,hD⟩ := bounded_framed hp hbd (root_cc hp)
  let T := D-C (constantCoeff D)
  have hT : theta (theta T)=B-expand p (Fact.out : p.Prime).ne_zero B := by
    simpa only [T,theta_sub,theta_C,sub_zero] using hD
  have hTz : constantCoeff T=0 := by simp [T]
  have hx := transport_pure hp c hc W (root_cc hp) bW B AW T hw hB hθ hT hAW hTz hQ
  have hq : Integrable p (pureQ c (C (2:(ℤ_[p]))*B) (C (2:(ℤ_[p]))*T)) := by
    rw [scaled_pure]; exact integrable_scale _ hx
  obtain ⟨Y,hY⟩ := hq
  refine ⟨C (2:(ℤ_[p]))*B,C (2:(ℤ_[p]))*T,Y,?_,by simp [hTz],scaled_theta 2 B T hT,hY.symm⟩
  rw [branchX_square,map_ofNat]
  simpa only [HasLD,W,Units.val_pow_eq_pow_val,Nat.cast_ofNat] using hB.pow 2

end
end A372214.Primitive

-- B3Anchor

namespace A372214.B3
open A372214.Framing A372214.Primitive A372214.Cartier PowerSeries A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma cyclo_ld (a : ℕ) (ha : 0<a) : HasLD (cycloUnit a ha : (PowerSeries (ℤ_[p]))ˣ) (mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0) := by
  let b : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0
  have hb : HasLD (cycloUnit a ha) b := by
    change theta (1-X^a)=b*(1-X^a)
    ext k
    rw [coeff_theta,map_sub,mul_sub b,mul_one,map_sub,coeff_mul_X_pow']
    simp only [b,coeff_mk,coeff_one,coeff_X_pow]
    by_cases h : a≤k
    · rw [if_pos h]
      have hk : 0<k := by omega
      have div : a∣k-a ↔ a∣k := Nat.dvd_sub_iff_left h dvd_rfl
      by_cases he : k=a
      · subst k; simp [ha,ha.ne']
      · have hk' : 0<k-a := by omega
        simp [hk, hk.ne', hk',he, div]
    · have hka : k≠a := by omega
      by_cases hk : k=0
      · simp [hk,ha.ne']
      · have hn : ¬a∣k := fun h' => h (Nat.le_of_dvd (by omega) h')
        simp [hk,hn,h,hka]
  exact hb

def Z (hp : 5≤p) : (PowerSeries (ℤ_[p]))ˣ := framed (W hp)^2
lemma Zval (hp : 5≤p) : (Z hp:(PowerSeries (ℤ_[p])))=branchX hp := (branchX_square hp).symm
lemma Zcc (hp : 5≤p) : constantCoeff (Z hp:(PowerSeries (ℤ_[p])))=1 := by
  change constantCoeff ((framed (W hp):(PowerSeries (ℤ_[p])))^2)=1
  rw [map_pow,framed_cc,ccW,one_pow]

lemma minus_anchor (hp : 5≤p) (M : ℕ) (hm : 0<M) :
    coeff (p*M) (((plus*(Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^(p*M))=coeff M (((plus*(Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) := by
  have he : plus*(Z hp)⁻¹=(framed (phi:(PowerSeries (ℤ_[p]))ˣ))⁻¹ := by rw [Z,identify]; simp [mul_comm,mul_left_comm]
  rw [he]
  let d (a : ℕ) : (PowerSeries (ℤ_[p])) := mk fun k => if 0<k ∧ a∣k then -(a:(ℤ_[p])) else 0
  let b := d 3+ (2:(PowerSeries (ℤ_[p])))*(-d 1)
  have hb : HasLD (phi:(PowerSeries (ℤ_[p]))ˣ) b := (cyclo_ld 3 (by decide)).mul ((cyclo_ld 1 (by decide)).inv.pow 2)
  have h (n : ℕ) : coeff n (((framed (phi:(PowerSeries (ℤ_[p]))ˣ))⁻¹:(PowerSeries (ℤ_[p]))ˣ).val^n)=coeff n (1-b) := by
    have ht := transfer_coeff (phi:(PowerSeries (ℤ_[p]))ˣ) b hb (by rw [ld_unique_value _ hb,cc_ld]) (-1) 1 n
    norm_num at ht
    simpa using ht
  rw [h,h]
  have cop := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    (show ¬p∣3 by intro hh; have := Nat.le_of_dvd (by decide : 0<3) hh; omega)).symm
  have hd : 3∣p*M ↔ 3∣M := cop.dvd_mul_left
  simp [b,d,two_mul,hm,hm.ne',Nat.mul_pos (Fact.out : p.Prime).pos hm,hd,(Nat.mul_pos (Fact.out : p.Prime).pos hm).ne']

end
end A372214.B3

-- B3Cubic

namespace A372214.B3
open PowerSeries A372214.Primitive A372214.Framing A372214.Cyclotomic A372214.Cartier
noncomputable section
variable {p : ℕ} [Fact p.Prime]

lemma plus_diag (n : ℕ) : coeff n (((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^n)=1 := by
  rw [plus_val]
  have h := Polynomial.coeff_one_add_X_pow (R:=(ℤ_[p])) n n
  simpa only [←Polynomial.coeff_coe,Polynomial.coe_pow,Polynomial.coe_add,Polynomial.coe_one,Polynomial.coe_X,Nat.choose_self,Nat.cast_one] using h

lemma cut_add' (F G : (PowerSeries (ℤ_[p]))) : cut p (F+G)=cut p F+cut p G := by ext; simp

lemma interp (c : (ℤ_[p])) (b d A D : (PowerSeries (ℤ_[p]))) :
    obstruction c (b+d) (A+D) =
      obstruction c b A+obstruction c b A+
      (pureQ c d D+pureQ c d D)-obstruction c (b-d) (A-D) := by
  unfold obstruction pureQ
  rw [theta_add,theta_sub,cut_add',cut_sub]
  rw [show (theta A+theta D)^2= (theta A)^2+(theta D)^2+(theta A*theta D+theta A*theta D) by ring,
    show (theta A-theta D)^2= (theta A)^2+(theta D)^2-(theta A*theta D+theta A*theta D) by ring]
  simp only [cut_add',cut_sub]
  ring

theorem cubic (hp : 5≤p) (M : ℕ) (hm : 0<M) :
    ((p*M:ℕ):(ℤ_[p]))^3 ∣ coeff (p*M) (((plus*Z hp:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^(p*M))-coeff M (((plus*Z hp:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^M) := by
  obtain ⟨b,T,hb,hT⟩ := bounded_plus (p:=p) hp
  let A := T-C (constantCoeff T)
  let c := half (p:=p) hp
  have hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b := by
    simpa only [A,theta_sub,theta_C,sub_zero] using hT
  have hAz : constantCoeff A=0 := by simp [A]
  have hP : constantCoeff ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by simp [plus_val]
  obtain ⟨d,D,V,hd,hDz,hD,hV⟩ := X_cartier (p:=p) hp
  have hz : HasLD (Z hp) d := by simpa only [HasLD,Zval] using hd
  have h0 := (criterion hp c (half_spec hp) plus b A hb hA hP hAz).mpr
    (fun m _ => by rw [plus_diag,plus_diag,sub_self]; exact dvd_zero _)
  have hQ : Integrable p (pureQ c d D) := ⟨V,hV.symm⟩
  have hminus : HasLD (plus*(Z hp)⁻¹) (b-d) := by simpa [sub_eq_add_neg] using hb.mul hz.inv
  have hZm : constantCoeff (((Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))) = 1 := by
    have h := congrArg constantCoeff (Z hp).mul_inv
    rw [map_mul,Zcc,one_mul,map_one] at h
    exact h
  have hm' := (criterion hp c (half_spec hp) _ (b-d) (A-D) hminus
    (by rw [theta_sub,theta_sub,hA,hD,map_sub]; ring)
    (by simp [hP,hZm]) (by simp [hAz,hDz])).mpr
    (fun m hm => by rw [minus_anchor hp m hm,sub_self]; exact dvd_zero _)
  apply (criterion hp c (half_spec hp) _ (b+d) (A+D) (hb.mul hz)
    (by rw [theta_add,theta_add,hA,hD,map_add]; ring)
    (by simp [hP,Zcc]) (by simp [hAz,hDz])).mp _ M hm
  rw [interp]
  exact integrable_sub (integrable_add (integrable_add h0 h0) (integrable_add hQ hQ)) hm'
end
end A372214.B3

-- B3Bridge

namespace A372214.B3
open PowerSeries A372214.Primitive A372214.Framing A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem bridge (hp : 5≤p) (G : (PowerSeries (ℤ_[p]))) (hG : G=1+2*X*G+X*G^2) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), coeff j (G^n))=coeff n (((plus*Z hp:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))^n) := by
  let P : (PowerSeries (ℤ_[p]))ˣ := plus
  let g := into P
  let t := param P
  let b := ld P
  have hpv : (P:(PowerSeries (ℤ_[p])))=1+X := plus_val
  have ht : t*(P:(PowerSeries (ℤ_[p])))=X := param_mul P
  have hEq := congrArg g hG
  simp only [map_add,map_one,map_mul,map_pow,map_ofNat,show g X=t from into_X P] at hEq
  have ha : X*((g G)^2+g G+1)=g G-1 := by
    have hh := congrArg (fun u : (PowerSeries (ℤ_[p])) => u*(P:(PowerSeries (ℤ_[p])))) hEq
    rw [hpv] at ht hh
    linear_combination -hh-((g G)^2+2*g G)*ht
  have hz := branchX_equation (p:=p) hp
  have hu : IsUnit (1-X*(g G+branchX hp+1)) := isUnit_iff_constantCoeff.mpr (by simp)
  have he : g G=branchX hp := by
    apply hu.mul_right_cancel
    linear_combination hz-ha
  have hd : b*(P:(PowerSeries (ℤ_[p])))=X := by
    rw [←(has_ld P),hpv,theta_add,theta_one,theta_X,zero_add]
  have ht' : 1-t=1-b := by
    rw [show t=b from P.isUnit.mul_right_cancel (ht.trans hd.symm)]
  have hg := congrArg g (mk_one_mul_one_sub_eq_one (ℤ_[p]))
  simp only [map_mul,map_sub,map_one,show g X=t from into_X P,ht'] at hg
  have hr := substitute_coeff P b t (G^n*mk 1) n (has_ld P) (param_zero P) (cc_ld P) ht
  rw [←Framing.sub_apply _ (param_zero P)] at hr
  change coeff n (g (G^n*mk 1)*((P:(PowerSeries (ℤ_[p])))^n*(1-b)))=_ at hr
  rw [map_mul g,map_pow g,he,show (branchX hp)^n*g (mk 1)*((P:(PowerSeries (ℤ_[p])))^n*(1-b))=((P:(PowerSeries (ℤ_[p])))*branchX hp)^n*(g (mk 1)*(1-b)) by rw [mul_pow]; ring,hg,mul_one] at hr
  rw [Units.val_mul,Zval,hr,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp
end
end A372214.B3

