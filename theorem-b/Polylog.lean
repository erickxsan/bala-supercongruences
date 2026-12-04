import Sym
namespace TheoremB.Dilog
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Framing A372214.Rational
  A372214.Taylor A372214.Primitive HahnSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]
structure Chart (p : ℕ) [Fact p.Prime] where
  z : PS p
  cc : constantCoeff z=1
  lin : IsUnit (coeff 1 z)
  symmetry : rescale (-1) z*z=1

theorem Chart.isUnit_z (T : Chart p) : IsUnit T.z := isUnit_iff_constantCoeff.mpr (T.cc ▸ isUnit_one)
theorem Chart.reflected (T : Chart p) : reflect (regular T.z)*regular T.z=1 := by
  rw [reflect_regular,←map_mul,T.symmetry,map_one]

variable (T : Chart p)

lemma branch_den_unit (a : ℕ) (ha : IsUnit (a:ℤ_[p])) (e m : ℕ) :
    IsUnit (1-(place e (T.z)^a)^(p^m)) := by
  let c := PadicInt.toZModPow (p:=p) (e+1)
  let Z := T.z
  have cc : constantCoeff Z=1 := T.cc
  have lin : IsUnit (coeff 1 Z) := T.lin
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
        simpa [coeff_one_pow_at_one Z cc] using (ha.mul lin).neg
      rw [PowerSeries.coeff_map]
      exact hl.map c

def branchFraction (a : ℕ) (ha : IsUnit (a:ℤ_[p])) (j : ℕ) : laurentRing p := by
  let Z := T.z
  let v (e : ℕ) := evaluate p e j (HahnSeries.C (Γ:=ℤ)) ((place e Z)^a)
    (branch_den_unit T a ha e (e+1))
  refine ⟨v,?_⟩
  intro e E h k
  let g := mapL (reduce p e E h)
  have hz : g (place E Z) = place e Z := HahnSeries.ext (funext (place_compatible Z e E h))
  have hza : g ((place E Z)^a) = (place e Z)^a := by rw [map_pow,hz]
  have hc : g.comp (HahnSeries.C (Γ:=ℤ)) = (HahnSeries.C (Γ:=ℤ)).comp (reduce p e E h) := by
    ext c : 1
    exact HahnSeries.map_C c _
  have he := eval_compatible Fact.out h j _ _ g hc ((place E Z)^a)
    (branch_den_unit T a ha E (E+1)) (hza ▸ branch_den_unit T a ha e (e+1))
  simp only [hza] at he
  exact congrArg (fun u : LaurentAt p e => u.coeff k) he

lemma diff_fraction (a : ℕ) (ha : 0<a) (hap : IsUnit (a:ℤ_[p])) (j : ℕ)
    (b : PowerSeries (ℤ_[p])) (hb : theta (T.z)=b*T.z) :
    diff (branchFraction T a hap (j+1))=
      (a:(laurentRing p))*regular b*branchFraction T a hap j := by
  let Z := T.z
  have hU : IsUnit Z := isUnit_iff_constantCoeff.mpr (by rw [show constantCoeff Z=1 from T.cc]; exact isUnit_one)
  have hpow : theta (Z^a)=(a:PowerSeries (ℤ_[p]))*b*Z^a := by
    have h : HasLD hU.unit b := hb
    exact h.pow a
  apply extL; intro e
  have hz : eulerL ((place e Z)^a)=(a:LaurentAt p e)*place e b*(place e Z)^a := by
    have eq := congrArg (project e) (euler_regular (Z^a))
    change eulerL (place e (Z^a))=place e (theta (Z^a)) at eq
    simpa [hpow] using eq
  have he := evaluated_derivative (Fact.out : p.Prime) e j ((place e Z)^a) (branch_den_unit T a hap e (e+1))
  apply ((hU.map (place e)).pow a).mul_left_cancel
  rw [hz] at he
  change (place e Z)^a*eulerL _=(place e Z)^a*project e _
  rw [map_mul,map_mul,map_natCast]
  exact he.trans (show _ = _ from by
    change project e (branchFraction T a hap j)*((a:LaurentAt p e)*place e b*(place e Z)^a) = _
    change _=(place e Z)^a*((a:LaurentAt p e)*place e b*project e (branchFraction T a hap j))
    ring)


lemma fraction_pair (a : ℕ) (hap : IsUnit (a:ℤ_[p])) (e : ℕ) :
    Represents HahnSeries.C ((place e T.z)^a)
      (P p e 1,project e (branchFraction T a hap 1)) := by
  refine ⟨numerator p e 1,A372214.Cyclotomic.den p e,?_,?_,?_⟩
  · simpa [A372214.Cyclotomic.den] using branch_den_unit T a hap e (e+1)
  · simpa [A372214.Cyclotomic.den] using fraction p e 1
  · simp only [A372214.Cyclotomic.den,Polynomial.eval₂_sub,Polynomial.eval₂_one,Polynomial.eval₂_pow,Polynomial.eval₂_X]
    exact eval_mul_den p e 1 HahnSeries.C ((place e T.z)^a) (branch_den_unit T a hap e (e+1))

lemma reflected_fraction (a : ℕ) (ha : 0<a) (hap : IsUnit (a:ℤ_[p])) (j : ℕ) :
    reflect (branchFraction T a hap j)=(-1:(laurentRing p))^(j+1)*branchFraction T a hap j := by
  apply extL; intro e
  let c := HahnSeries.C (Γ:=ℤ) (R:=Res p e)
  let r := reflL (R:=Res p e)
  let t := (project e (regular T.z))^a
  let u := (((T.isUnit_z.map regular).map (project e)).pow a).unit
  have hprod := congrArg (fun x : (laurentRing p) => project e (x^a)) (T.reflected)
  simp only [mul_pow,map_pow,map_mul,one_pow,map_one] at hprod
  have hr : r t=↑u⁻¹ := by
    apply u.isUnit.mul_right_cancel
    rw [u.inv_mul]
    change r ((project e (regular T.z))^a)*(project e (regular T.z))^a=1
    rw [map_pow]
    exact hprod
  have hden : IsUnit (1-(u:LaurentAt p e)^(p^(e+1))) := branch_den_unit T a hap e (e+1)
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


private theorem single_ratio (hp : 5≤p) :
    (1-(X:PS p))^p=subst (-freeP) (smallExp hp (p:ℤ_[p]) (dvd_refl _))*(1-X^p) := by
  have h := exponential_ratio hp (cycloUnit 1 (by decide)) (by change constantCoeff (1-(X:PS p)^1)=1; simp)
    freeBeta (-freeP) freeBeta_ld freeP_deriv (by simp [freeP_zero])
  change (1-(X:PS p)^1)^p=expand p _ (1-X^1)*_ at h
  simpa only [pow_one,map_sub,map_one,expand_X,mul_comm] using h

theorem exp_factor (hp : 5≤p) (a : ℕ) (ha : IsUnit (a:ℤ_[p])) :
    let z := regular T.z ^ a
    (1-z)^p=expAt hp (-branchFraction T a ha 1)*(1-z^p) := by
  intro z
  apply extL; intro e
  let c := HahnSeries.C (Γ:=ℤ) (R:=Res p e)
  let Z := project e z
  let t := variablePair c Z
  let h := PadicInt.toZModPow (p:=p) (e+1)
  let f : pairs c Z := ⟨_,by change Represents c ((project e) ((regular T.z)^a)) _; rw [map_pow]; exact fraction_pair T a ha e⟩
  let g := -f
  have hG : g.val.1=PowerSeries.map h (-freeP (p:=p)) := by
    change -P p e 1=_
    rw [map_neg,freeP_reduce]
  have hG' : g.val.2=project e (-branchFraction T a ha 1) := by exact (map_neg ..).symm
  obtain ⟨P,hP,hP'⟩ := expPoly hp e
  let E := P.eval₂ (constants c Z) g
  let l := (RingHom.fst _ _).comp (pairs c Z).subtype
  let r := (RingHom.snd _ _).comp (pairs c Z).subtype
  have hl : l E=PowerSeries.map h (subst (-freeP) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))) := by
    have h0 : constantCoeff (-freeP (p:=p))=0 := by
      simp [freeP_zero]
    have hg0 : constantCoeff g.val.1=0 := by
      rw [hG,←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply,h0,map_zero]
    have hm : PowerSeries.map h (subst (-freeP) (smallExp hp (p:(ℤ_[p])) (dvd_refl _)))=
        subst g.val.1 (P:PowerSeries (Res p e)) := by
      rw [hG,hP]
      exact PowerSeries.map_subst (h:=h) (HasSubst.of_constantCoeff_zero' h0) _
    rw [hm,subst_coe (HasSubst.of_constantCoeff_zero' hg0)]
    change l (P.eval₂ _ _)=P.eval₂ PowerSeries.C _
    rw [Polynomial.hom_eval₂]; rfl
  have hr : r E=project e (expAt hp (-branchFraction T a ha 1)) := by
    change r (P.eval₂ _ _)=Polynomial.eval _ (pol e (expR hp))
    rw [←hP',Polynomial.eval_map,Polynomial.hom_eval₂]
    change P.eval₂ c g.val.2=P.eval₂ c _
    rw [hG']
  have hf := congrArg (PowerSeries.map h) (single_ratio (p:=p) hp)
  simp only [map_mul,map_pow,map_sub,map_one,PowerSeries.map_X,←hl] at hf
  let U := (1-t)^p
  let V := E*(1-t^p)
  have hfst : l U=l V := by
    simpa only [U,V,map_mul,map_pow,map_sub,map_one,show l t=X from rfl] using hf
  have he : r U=r V := unique c Z U V hfst
  simp only [U,V,map_mul,map_pow,map_sub,map_one,show r t=Z from rfl] at he
  rw [hr] at he
  simpa only [map_mul,map_pow,map_sub,map_one] using he



end
end TheoremB.Dilog



