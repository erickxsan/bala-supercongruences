import Mathlib

-- Credit: @erickxsan

-- CyclotomicFractions

namespace A372214.Cyclotomic
open PowerSeries

/-- Precision index e corresponds to reduction modulo p^(e+1). -/
abbrev Res (p e : ℕ) := ZMod (p^(e+1))

def reduce (p e E : ℕ) (h : e ≤ E) : Res p E →+* Res p e :=
  ZMod.castHom (pow_dvd_pow _ (Nat.succ_le_succ h)) _

def unitIndex {p : ℕ} (hp : p.Prime) (e k : ℕ) (hk : ¬p∣k) : (Res p e)ˣ :=
  ZMod.unitOfCoprime k ((hp.coprime_iff_not_dvd.mpr hk).symm.pow_right _)

noncomputable def weight (p e j k : ℕ) : Res p e :=
  if p ∣ k then 0 else (k : Res p e)⁻¹ ^ j

lemma reduce_weight {p e E : ℕ} (hp : p.Prime) (h : e ≤ E) (j k : ℕ) :
    reduce p e E h (weight p E j k) = weight p e j k := by
  by_cases hk : p∣k
  · simp [weight,hk]
  simp only [weight,if_neg hk,map_pow]
  congr 1
  let u := unitIndex hp E k hk
  have hu : (u : Res p E) = k := ZMod.coe_unitOfCoprime ..
  rw [←hu,ZMod.inv_coe_unit]
  let v := Units.map (reduce p e E h).toMonoidHom u
  have hv : (v : Res p e) = k := by change (reduce p e E h) (u : Res p E) = _; simp [hu]
  rw [←hv,ZMod.inv_coe_unit]
  exact congrArg Units.val (map_inv (Units.map (reduce p e E h).toMonoidHom) u)

lemma period (p e j k : ℕ) :
    weight p e j (k+p^(e+1)) = weight p e j k := by
  have hd : p ∣ p^(e+1) := dvd_pow_self _ (by omega)
  simp [weight, Nat.dvd_add_left hd, Nat.cast_add]

noncomputable def P (p e j : ℕ) : PowerSeries (Res p e) :=
  mk (weight p e j)

theorem compatible {p e E : ℕ} (hp : p.Prime) (h : e ≤ E) (j : ℕ) :
    map (reduce p e E h) (P p E j) = P p e j := by
  ext k
  simpa [P] using reduce_weight hp h j k

noncomputable def numerator (p e j : ℕ) : Polynomial (Res p e) :=
  trunc (p^(e+1)) (P p e j)

/-- The expansion is represented by a single period over a geometric denominator. -/
theorem fraction (p e j : ℕ) :
    P p e j * (1-X^(p^(e+1))) = (numerator p e j : PowerSeries (Res p e)) := by
  ext k
  rw [mul_sub,mul_one,map_sub,coeff_mul_X_pow',Polynomial.coeff_coe,numerator,coeff_trunc]
  by_cases h : p^(e+1) ≤ k
  · simp only [if_pos h,if_neg (by omega : ¬k<p^(e+1)),P,coeff_mk]
    apply sub_eq_zero.mpr
    simpa [Nat.sub_add_cancel h] using period p e j (k-p^(e+1))
  · simp [h, Nat.lt_of_not_ge h]

noncomputable def theta {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  mk fun k => (k:R)*coeff k F

theorem theta_P {p : ℕ} (hp : p.Prime) (e j : ℕ) :
    theta (P p e (j+1)) = P p e j := by
  ext k
  simp only [theta,P,coeff_mk,weight]
  by_cases hk : p∣k
  · simp [hk]
  simp only [if_neg hk]
  let u := unitIndex hp e k hk
  have hu : (u : Res p e) = k := ZMod.coe_unitOfCoprime ..
  rw [←hu,ZMod.inv_coe_unit,pow_succ' _ j,←mul_assoc,u.mul_inv,one_mul]

end A372214.Cyclotomic

-- CyclotomicLocalization

namespace A372214.Cyclotomic
open Polynomial
variable {S T : Type*} [CommRing S] [CommRing T]

theorem denominator_unit {p : ℕ} (hp : p.Prime) (hn : IsNilpotent (p:S))
    (z : S) (hz : IsUnit (1-z)) (m : ℕ) : IsUnit (1-z^(p^m)) := by
  obtain ⟨r,hr⟩ := exists_add_pow_prime_pow_eq hp (1-z) z m
  rw [sub_add_cancel,one_pow] at hr
  have he : 1-z^(p^m) = (1-z)^(p^m) + (p:S)*((1-z)*z*r) := by
    linear_combination hr
  rw [he]
  have hn' : IsNilpotent ((p:S)*((1-z)*z*r)) := by
    obtain ⟨a,ha⟩ := hn
    exact ⟨a,by simp [mul_pow,ha]⟩
  exact hn'.isUnit_add_left_of_commute (hz.pow _) (Commute.all ..)

noncomputable def den (p e : ℕ) : Polynomial (Res p e) := 1-X^(p^(e+1))

theorem cross {p e E : ℕ} (hp : p.Prime) (h : e≤E) (j : ℕ) :
    (numerator p E j).map (reduce p e E h) * den p e =
    numerator p e j * (den p E).map (reduce p e E h) := by
  apply Polynomial.coe_injective (R := Res p e)
  push_cast
  have hbig := congrArg (PowerSeries.map (reduce p e E h)) (fraction p E j)
  simp only [map_mul,map_sub,map_one,map_pow,PowerSeries.map_X,compatible hp h] at hbig
  simp only [den,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X]
  have hm : ((numerator p E j).map (reduce p e E h) : PowerSeries (Res p e)) =
      PowerSeries.map (reduce p e E h) (numerator p E j : PowerSeries (Res p E)) := by
    ext k
    simp
  rw [hm, ←hbig, ←fraction p e j]
  ring

noncomputable def evaluate (p e j : ℕ) (c : Res p e →+* S) (z : S)
    (h : IsUnit (1-z^(p^(e+1)))) : S :=
  (numerator p e j).eval₂ c z * ↑h.unit⁻¹

theorem eval_mul_den (p e j : ℕ) (c : Res p e →+* S) (z : S)
    (h : IsUnit (1-z^(p^(e+1)))) :
    evaluate p e j c z h * (1-z^(p^(e+1))) = (numerator p e j).eval₂ c z := by
  unfold evaluate
  rw [mul_assoc, show (↑h.unit⁻¹ : S) * (1-z^(p^(e+1))) = 1 from h.unit.inv_mul, mul_one]

theorem eval_compatible {p e E : ℕ} (hp : p.Prime) (hle : e≤E) (j : ℕ)
    (c : Res p E →+* S) (c' : Res p e →+* T) (g : S →+* T)
    (hc : g.comp c = c'.comp (reduce p e E hle)) (z : S)
    (h : IsUnit (1-z^(p^(E+1)))) (h' : IsUnit (1-(g z)^(p^(e+1)))) :
    g (evaluate p E j c z h) = evaluate p e j c' (g z) h' := by
  have hm := congrArg (fun a : Polynomial (Res p e) => a.eval₂ c' (g z)) (cross hp hle j)
  simp only [eval₂_mul, eval₂_map, den, eval₂_sub,eval₂_one,eval₂_pow,eval₂_X,
    ←hc, ← map_pow, ← map_one g, ← map_sub g] at hm
  apply (h.map g).mul_left_cancel
  apply h'.mul_left_cancel
  have hbig := congrArg g (eval_mul_den p E j c z h)
  rw [map_mul, Polynomial.hom_eval₂] at hbig
  have hsmall := eval_mul_den p e j c' (g z) h'
  rw [map_sub g, map_one, map_pow] at hm
  linear_combination (1-(g z)^(p^(e+1)))*hbig + hm - g (1-z^(p^(E+1)))*hsmall

end A372214.Cyclotomic

-- CompatibleLaurent

namespace A372214.Cyclotomic
open PowerSeries
noncomputable section

def scalars (p : ℕ) : Subring (∀ n : ℕ, ZMod (p^n)) where
  carrier := {a | ∀ i j (h : i≤j), ZMod.castHom (pow_dvd_pow p h) _ (a j) = a i}
  zero_mem' := by intros i j h; exact map_zero _
  one_mem' := by intros i j h; exact map_one _
  add_mem' := by intro a b ha hb i j h; exact (map_add ..).trans (congrArg₂ _ (ha i j h) (hb i j h))
  neg_mem' := by intro a ha i j h; exact (map_neg ..).trans (congrArg _ (ha i j h))
  mul_mem' := by intro a b ha hb i j h; exact (map_mul ..).trans (congrArg₂ _ (ha i j h) (hb i j h))

def proj (p n : ℕ) : scalars p →+* ZMod (p^n) :=
  (Pi.evalRingHom _ n).comp (scalars p).subtype

lemma proj_compatible (p i j : ℕ) (h : i≤j) :
    (ZMod.castHom (pow_dvd_pow p h) _).comp (proj p j) = proj p i := by
  ext x
  exact x.property i j h

def coeffLimit {p : ℕ} [Fact p.Prime] : scalars p →+* ℤ_[p] :=
  PadicInt.lift (proj_compatible p)

lemma limit_spec {p : ℕ} [Fact p.Prime] (a : scalars p) (n : ℕ) :
    PadicInt.toZModPow n (coeffLimit a) = a.val n :=
  DFunLike.congr_fun (PadicInt.lift_spec (proj_compatible p) n) a

abbrev LaurentAt (p e : ℕ) := LaurentSeries (Res p e)

def LaurentCompatible {p : ℕ} (F : ∀ e, LaurentAt p e) : Prop :=
  ∀ e E (h : e≤E) (k : ℤ), reduce p e E h ((F E).coeff k) = (F e).coeff k

def scalarAt {p : ℕ} {F : ∀ e, LaurentAt p e} (hF : LaurentCompatible F) (k : ℤ) :
    scalars p := by
  let a : ∀ n, ZMod (p^n) := fun n => match n with
    | 0 => 0
    | e+1 => (F e).coeff k
  refine ⟨a,?_⟩
  intro i j h
  cases i with
  | zero =>
    have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim .. 
  | succ e =>
    cases j with
    | zero => omega
    | succ E => exact hF e E (by omega) k

/-- A Laurent family whose Euler derivative has zero negative coefficients
at every precision has no negative coefficients at any precision. -/
theorem negative_vanish {p : ℕ} [Fact p.Prime] {F : ∀ e, LaurentAt p e}
    (hF : LaurentCompatible F)
    (hd : ∀ e (k : ℤ), k<0 → (k : Res p e)*(F e).coeff k=0)
    (e : ℕ) (k : ℤ) (hk : k<0) : (F e).coeff k=0 := by
  let a := scalarAt hF k
  have hz : (k:ℤ_[p]) * coeffLimit a = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    cases n with
    | zero =>
      have : Subsingleton (ZMod (p^0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim ..
    | succ d =>
      rw [map_mul,map_intCast,limit_spec,map_zero]
      exact hd d k hk
  have hzero := (mul_eq_zero.mp hz).resolve_left (Int.cast_ne_zero.mpr (by omega))
  change a.val (e+1) = 0
  rw [←limit_spec,hzero,map_zero]

def regularPart {p : ℕ} [Fact p.Prime] {F : ∀ e, LaurentAt p e}
    (hF : LaurentCompatible F) : PowerSeries ℤ_[p] :=
  mk fun n => coeffLimit (scalarAt hF n)

theorem regularPart_coeff {p : ℕ} [Fact p.Prime] {F : ∀ e, LaurentAt p e}
    (hF : LaurentCompatible F) (e n : ℕ) :
    PadicInt.toZModPow (e+1) (coeff n (regularPart hF)) = (F e).coeff n := by
  rw [regularPart,coeff_mk]
  exact limit_spec (scalarAt hF n) (e+1)

end
end A372214.Cyclotomic

-- SymmetricCoordinate

namespace A372214.Symmetric
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

private def den : PowerSeries R := (1+X)^4 + (1+X)^2 + 1

private lemma cc_den : constantCoeff (den : PowerSeries R) = 3 := by
  simp [den, constantCoeff_X]
  norm_num

private def parameter (h3 : IsUnit (3:R)) : PowerSeries R :=
  X*((2+X)*(1+X)*den.invOfUnit h3.unit)

private lemma cc_param (h3 : IsUnit (3:R)) : constantCoeff (parameter h3)=0 := by
  simp [parameter,constantCoeff_X]

private lemma linear_param (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    IsUnit (coeff 1 (parameter h3)) := by
  simpa [parameter,coeff_one_mul,coeff_one_X,constantCoeff_X,constantCoeff_invOfUnit,map_ofNat] using h2.mul h3.unit⁻¹.isUnit

def rootMinusOne (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : PowerSeries R :=
  (parameter h3).substInvOfIsUnit (linear_param h2 h3)

def w (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : PowerSeries R := 1+rootMinusOne h2 h3

def z (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : PowerSeries R := (w h2 h3)^2

theorem cc_w (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    constantCoeff (w h2 h3)=1 := by
  simp [w,rootMinusOne,constantCoeff_substInvOfIsUnit]

theorem cc_z (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    constantCoeff (z h2 h3)=1 := by simp [z,cc_w]

/-- With s the formal indeterminate, s(z²+z+1)=(z-1)√z. -/
theorem branch (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) :
    X*((z h2 h3)^2 + z h2 h3 + 1)=(z h2 h3-1)*w h2 h3 := by
  let t := rootMinusOne h2 h3
  have ht : HasSubst t := HasSubst.substInvOfIsUnit ..
  let g := substAlgHom (R := R) ht (S := R)
  have hg : g (parameter h3) = X := by
    dsimp only [g]
    rw [coe_substAlgHom]
    exact subst_substInvOfIsUnit_right _ (cc_param h3) (linear_param h2 h3)
  have hprod : parameter h3 * den = X*(2+X)*(1+X) := by
    unfold parameter
    simp only [mul_assoc,invOfUnit_mul _ _ (cc_den.trans h3.unit_spec.symm),mul_one]
  have hh := congrArg g hprod
  simp only [map_mul, hg,den,map_add,map_pow,map_one,map_ofNat,substAlgHom_X,g] at hh
  change X*(((1+t)^2)^2+(1+t)^2+1) = ((1+t)^2-1)*(1+t)
  linear_combination hh

theorem linear_z (h2 : IsUnit (2:R)) (h3 : IsUnit (3:R)) : coeff 1 (z h2 h3)=3 := by
  have hh := congrArg (coeff 1) (branch h2 h3)
  simp [coeff_one_mul,cc_z,cc_w] at hh
  linear_combination -hh

end
end A372214.Symmetric

-- LaurentCalculus

namespace A372214.Cyclotomic
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def mapL (g : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map g
  map_zero' := HahnSeries.map_zero g.toZeroHom
  map_one' := HahnSeries.map_one g.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add g.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul g.toNonUnitalRingHom

@[simp] theorem coeff_mapL (g : R →+* S) (F : LaurentSeries R) (k : ℤ) :
    (mapL g F).coeff k = g (F.coeff k) := rfl

def eulerL (F : LaurentSeries R) : LaurentSeries R where
  coeff k := (k:R)*F.coeff k
  isPWO_support' := F.isPWO_support.mono (by
    intro k hk hzero
    exact hk (by simp [hzero]))

@[simp] theorem coeff_eulerL (F : LaurentSeries R) (k : ℤ) :
    (eulerL F).coeff k = (k:R)*F.coeff k := rfl

private lemma support_eulerL (F : LaurentSeries R) :
    (eulerL F).support ⊆ F.support := by
  intro k hk hz
  exact hk (by simp [hz])

lemma eulerL_add (F G : LaurentSeries R) : eulerL (F+G)=eulerL F+eulerL G := by
  ext k
  simp [mul_add]

lemma eulerL_mul (F G : LaurentSeries R) :
    eulerL (F*G)=eulerL F*G+F*eulerL G := by
  classical
  ext k
  rw [coeff_eulerL,HahnSeries.coeff_add,HahnSeries.coeff_mul,
    HahnSeries.coeff_mul_left' F.isPWO_support (support_eulerL F),
    HahnSeries.coeff_mul_right' G.isPWO_support (support_eulerL G),
    Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij hij
  have he : ij.1+ij.2=k := (Finset.mem_antidiagonal.mp hij).2.2
  rw [←he,Int.cast_add,coeff_eulerL,coeff_eulerL]
  ring

def laurentRing (p : ℕ) : Subring (∀ e, LaurentAt p e) where
  carrier := { F | LaurentCompatible F }
  zero_mem' := by intro e E h k; simp
  one_mem' := by
    intro e E h k
    exact congrArg (fun v : LaurentAt p e => v.coeff k) (map_one (mapL (reduce p e E h)))
  add_mem' := by intro a b ha hb e E h k; exact (map_add ..).trans (congrArg₂ _ (ha e E h k) (hb e E h k))
  neg_mem' := by intro a ha e E h k; exact (map_neg ..).trans (congrArg _ (ha e E h k))
  mul_mem' := by
    intro a b ha hb e E h k
    have ha' : mapL (reduce p e E h) (a E) = a e := HahnSeries.ext (funext (ha e E h))
    have hb' : mapL (reduce p e E h) (b E) = b e := HahnSeries.ext (funext (hb e E h))
    exact congrArg (fun v : LaurentAt p e => v.coeff k) ((map_mul ..).trans (congrArg₂ (·*·) ha' hb'))

def euler {p : ℕ} (F : laurentRing p) : laurentRing p :=
  ⟨fun e => eulerL (F.val e), by
    intro e E h k
    simp only [coeff_eulerL,map_mul,map_intCast,F.property e E h k]⟩

lemma euler_add {p : ℕ} (F G : laurentRing p) : euler (F+G) = euler F+euler G :=
  Subtype.ext (funext fun e => eulerL_add (F.val e) (G.val e))

lemma euler_mul {p : ℕ} (F G : laurentRing p) : euler (F*G) = euler F*G+F*euler G :=
  Subtype.ext (funext fun e => eulerL_mul (F.val e) (G.val e))

end
end A372214.Cyclotomic

-- BranchLocalization

namespace A372214.Cyclotomic
open PowerSeries HahnSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padic_unit_of_lt {k : ℕ} (hk : 0<k) (hlt : k<p) : IsUnit (k:ℤ_[p]) := by
  by_contra h
  obtain ⟨v,hv⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp (PadicInt.not_isUnit_iff.mp h)
  have hmod := congrArg PadicInt.toZMod hv
  simp only [map_natCast,map_mul,ZMod.natCast_self,zero_mul] at hmod
  exact (Nat.not_dvd_of_pos_of_lt hk hlt) ((ZMod.natCast_eq_zero_iff ..).mp hmod)

def branchZ (hp : 5≤p) : PowerSeries ℤ_[p] :=
  A372214.Symmetric.z (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega))
    (by exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))

abbrev place (e : ℕ) : PowerSeries ℤ_[p] →+* LaurentAt p e :=
  (ofPowerSeries ℤ _).comp (PowerSeries.map (PadicInt.toZModPow (e+1)))

lemma neg_coeff_regular {R : Type*} [CommRing R] (F : PowerSeries R) {k : ℤ} (hk : k<0) :
    ((ofPowerSeries ℤ R) F).coeff k=0 := by
  rw [ofPowerSeries_apply]
  apply embDomain_of_notMem_range
  intro ⟨n,hn⟩
  change (n:ℤ)=k at hn
  omega

lemma place_compatible (F : PowerSeries ℤ_[p]) :
    LaurentCompatible (fun e => place e F) := by
  intro e E h k
  by_cases hk : k<0
  · simp only [place,RingHom.comp_apply,neg_coeff_regular _ hk,map_zero]
  · lift k to ℕ using (by omega) with k
    simp only [place,RingHom.comp_apply,ofPowerSeries_apply_coeff,PowerSeries.coeff_map]
    exact DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.succ_le_succ h)) _

lemma local_unit {R : Type*} [CommRing R] (F : PowerSeries R)
    (hc : constantCoeff F=0) (hl : IsUnit (coeff 1 F)) :
    IsUnit (ofPowerSeries ℤ R F) := by
  obtain ⟨V,h⟩ := X_dvd_iff.mpr hc
  have hv : IsUnit V := isUnit_iff_constantCoeff.mpr (by simpa [h,coeff_one_mul] using hl)
  rw [h,map_mul,ofPowerSeries_X]
  apply IsUnit.mul _ (hv.map _)
  apply isUnit_iff_exists_inv.mpr
  refine ⟨single (-1:ℤ) (1:R),?_⟩
  rw [single_mul_single]
  norm_num

lemma coeff_one_pow_at_one {R : Type*} [CommRing R] (F : PowerSeries R) (hc : constantCoeff F=1)
    (a : ℕ) : coeff 1 (F^a) = (a:R)*coeff 1 F := by
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ,coeff_one_mul,ih]; simp [hc]; ring

lemma branch_den_unit (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (e m : ℕ) :
    IsUnit (1-(place e (branchZ hp)^a)^(p^m)) := by
  let c := PadicInt.toZModPow (p:=p) (e+1)
  let Z := branchZ hp
  have cc : constantCoeff Z=1 := A372214.Symmetric.cc_z _ _
  have lin : coeff 1 Z=3 := A372214.Symmetric.linear_z _ _
  apply denominator_unit Fact.out
  · refine ⟨e+1,?_⟩
    have h : (p:Res p e)^(e+1)=0 := by rw [←Nat.cast_pow]; exact ZMod.natCast_self _
    simpa only [map_pow,map_natCast,map_zero] using congrArg (HahnSeries.C (Γ:=ℤ)) h
  · change IsUnit (1-(place e Z)^a)
    rw [←map_pow, ←map_one (place e), ←map_sub]
    change IsUnit (ofPowerSeries ℤ _ (PowerSeries.map c (1-Z^a)))
    apply local_unit
    · rw [←coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,coeff_zero_eq_constantCoeff_apply]
      simp [cc]
    · have hl : IsUnit (coeff 1 (1-Z^a)) := by
        simpa [coeff_one_pow_at_one Z cc,lin] using
          ((padic_unit_of_lt ha hap).mul (show IsUnit (3:ℤ_[p]) by
            exact_mod_cast padic_unit_of_lt (p:=p) (k:=3) (by decide) (by omega))).neg
      rw [PowerSeries.coeff_map]
      exact hl.map c

def branchFraction (hp : 5≤p) (a : ℕ) (ha : 0<a) (hap : a<p) (j : ℕ) : laurentRing p := by
  let Z := branchZ hp
  let v (e : ℕ) := evaluate p e j (HahnSeries.C (Γ:=ℤ)) ((place e Z)^a)
    (branch_den_unit hp a ha hap e (e+1))
  refine ⟨v,?_⟩
  intro e E h k
  let g := mapL (reduce p e E h)
  have hz : g (place E Z) = place e Z := HahnSeries.ext (funext (place_compatible Z e E h))
  have hza : g ((place E Z)^a) = (place e Z)^a := by rw [map_pow,hz]
  have hc : g.comp (HahnSeries.C (Γ:=ℤ)) = (HahnSeries.C (Γ:=ℤ)).comp (reduce p e E h) := by
    ext c : 1
    exact HahnSeries.map_C c _
  have he := eval_compatible Fact.out h j _ _ g hc ((place E Z)^a)
    (branch_den_unit hp a ha hap E (E+1)) (hza ▸ branch_den_unit hp a ha hap e (e+1))
  simp only [hza] at he
  exact congrArg (fun u : LaurentAt p e => u.coeff k) he

end
end A372214.Cyclotomic

-- FormalPrimitive

namespace A372214.Primitive
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def integral (F : PowerSeries K) : PowerSeries K :=
  mk fun n => coeff n F / (n:K)

theorem theta_integral (F : PowerSeries K) (hF : constantCoeff F=0) :
    Cyclotomic.theta (integral F)=F := by
  ext n
  simp only [Cyclotomic.theta,integral,coeff_mk]
  cases n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hF.symm
  | succ n => field_simp

theorem integral_unique {F A : PowerSeries K} (hz : constantCoeff A=0)
    (h : Cyclotomic.theta A=F) : integral F=A := by
  subst F
  ext n
  simp only [integral,Cyclotomic.theta,coeff_mk]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,hz]
  | succ n => field_simp

variable {p : ℕ} [Fact p.Prime]

def zQ (hp : 5≤p) : PowerSeries ℚ_[p] :=
  PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (Cyclotomic.branchZ hp)

lemma cc_zQ (hp : 5≤p) : constantCoeff (zQ hp)=1 := by
  rw [←coeff_zero_eq_constantCoeff_apply,zQ,coeff_map,coeff_zero_eq_constantCoeff_apply]
  simp [Cyclotomic.branchZ,Symmetric.cc_z]

def logZ (hp : 5≤p) : PowerSeries ℚ_[p] := logOf (zQ hp)

def defect (hp : 5≤p) : PowerSeries ℚ_[p] :=
  logZ hp - C ((p:ℚ_[p])⁻¹) * expand p (Fact.out : p.Prime).ne_zero (logZ hp)

lemma cc_defect (hp : 5≤p) : constantCoeff (defect hp)=0 := by
  have hl : constantCoeff (logZ hp)=0 := constantCoeff_logOf (cc_zQ hp)
  have he : constantCoeff (expand p (Fact.out : p.Prime).ne_zero (logZ hp))=0 := by
    rw [←coeff_zero_eq_constantCoeff_apply,coeff_expand,if_pos (dvd_zero _),Nat.zero_div,
      coeff_zero_eq_constantCoeff_apply,hl]
  simp [defect,hl,he]

def canonical (hp : 5≤p) := integral (defect hp)

theorem theta_canonical (hp : 5≤p) :
    Cyclotomic.theta (canonical hp)=defect hp :=
  theta_integral _ (cc_defect hp)

theorem canonical_zero (hp : 5≤p) : constantCoeff (canonical hp)=0 := by
  rw [←coeff_zero_eq_constantCoeff_apply,canonical,integral,coeff_mk]
  simp

end
end A372214.Primitive

