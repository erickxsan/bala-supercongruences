import Polarization
import Special

namespace TheoremB
open A372214 A372214.B3 A372214.Primitive A372214.Framing A372214.Cartier A372214.Cyclotomic PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cubic_two (hp : 5≤p) (k M : ℕ) (t : ℤ) :
    ((p*M:ℕ):ℤ_[p])^3 ∣
      coeff (p*(k*M)) (((plus^k*B3.Z hp^t : (PS p)ˣ):PS p)^(p*M)) -
      coeff (k*M) (((plus^k*B3.Z hp^t : (PS p)ˣ):PS p)^M) := by
  obtain ⟨b,T,hb,hT⟩ := bounded_plus (p:=p) hp
  let A := T-C (constantCoeff T)
  let c := half (p:=p) hp
  have hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b := by
    simpa only [A,theta_sub,theta_C,sub_zero] using hT
  have hAz : constantCoeff A=0 := by simp [A]
  have hP : constantCoeff ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by simp [plus_val]
  obtain ⟨d,D,V,hd,hDz,hD,hV⟩ := X_cartier (p:=p) hp
  have hz : HasLD (B3.Z hp) d := by simpa only [HasLD,Zval] using hd
  have h0 := (criterion hp c (half_spec hp) plus b A hb hA hP hAz).mpr
    (fun m _ => by rw [plus_diag,plus_diag,sub_self]; exact dvd_zero _)
  have hQ : Integrable p (pureQ c d D) := ⟨V,hV.symm⟩
  have hminus : HasLD (plus*(B3.Z hp)⁻¹) (b-d) := by simpa [sub_eq_add_neg] using hb.mul hz.inv
  have hZm : constantCoeff (((B3.Z hp)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))) = 1 := by
    have h := congrArg constantCoeff (B3.Z hp).mul_inv
    rw [map_mul,Zcc,one_mul,map_one] at h
    exact h
  have hm' := (criterion hp c (half_spec hp) _ (b-d) (A-D) hminus
    (by rw [theta_sub,theta_sub,hA,hD,map_sub]; ring)
    (by simp [hP,hZm]) (by simp [hAz,hDz])).mpr
    (fun m hm => by rw [minus_anchor hp m hm,sub_self]; exact dvd_zero _)
  let u := plus^k*B3.Z hp^t
  have hU : HasLD u (C (k:ℤ_[p])*b+C (t:ℤ_[p])*d) := by
    simpa only [map_natCast,map_intCast] using (hb.pow k).mul (hz.zpow t)
  have ccZ : Units.map (constantCoeff (R:=ℤ_[p])).toMonoidHom (B3.Z hp) = 1 := by
    apply Units.ext; exact Zcc hp
  have hcc : constantCoeff (u:PS p) = 1 := by
    have ht : constantCoeff ((B3.Z hp^t : (PS p)ˣ):PS p)=1 := by
      change (↑(Units.map constantCoeff.toMonoidHom (B3.Z hp^t)):ℤ_[p])=1
      rw [map_zpow,ccZ,one_zpow]; rfl
    simp [u,hP,ht]
  apply degree_criterion hp c (half_spec hp) u _ _ hU _ hcc M k
      (polar_integrable k t c b d A D h0 hQ hm')
  simp only [theta_add,theta_scale',hA,hD,map_add,map_mul,expand_C]; ring
  where
    theta_scale' (a : ℤ_[p]) (F : PS p) : theta (C a*F)=C a*theta F := by
      rw [theta_mul,theta_C,zero_mul,zero_add]

private theorem z_equation : X*((z 2:S)^2+(z 2:S)+1)=(z 2:S)-1 := by
  apply into_inj (phi 2)
  have hz : into (phi 2) (z 2:S)=(R 2:S) := into_out _ _
  simp only [map_mul,map_pow,map_sub,map_add,map_one,into_X,hz]
  apply (phi 2).isUnit.mul_right_cancel
  have h := R_spec 2
  have hφ : (phi 2:S)=(R 2:S)-X := rfl
  have ht := param_mul (phi 2)
  simp only [map_ofNat] at h
  linear_combination (norm := ring_nf) ((R 2:S)^2+(R 2:S)+1)*ht -
    ((R 2:S)-1)*hφ - (R 2:S)*h

private def toP (p : ℕ) [Fact p.Prime] := PowerSeries.map (Int.castRingHom ℤ_[p])

private theorem z_map (hp : 5≤p) : toP p (z 2:S) = (B3.Z hp:PS p) := by
  rw [Zval]
  have hz := congrArg (toP p) z_equation
  simp only [map_mul,map_pow,map_add,map_one,map_sub,toP,map_X] at hz
  have hu : IsUnit (1-X*(toP p (z 2:S)+branchX hp+1)) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hu.mul_right_cancel
  dsimp only [toP]
  linear_combination branchX_equation hp-hz

private theorem coeff_two (hp : 5≤p) (k M : ℕ) (t : ℤ) :
    ((coeff (k*M) (K 2*((R 2^(((k:ℤ)+t)*M):Sˣ):S)) : ℤ) : ℤ_[p]) =
      coeff (k*M) (((plus^k*B3.Z hp^t : (PS p)ˣ):PS p)^M) := by
  rw [show ((k:ℤ)+t)*M=((k*M:ℕ):ℤ)+t*M by push_cast; ring,←repr]
  have hz : Units.map (toP p).toMonoidHom (z 2)=B3.Z hp := Units.ext (z_map hp)
  have ht (j : ℤ) : toP p ((z 2^j:Sˣ):S) = (↑(B3.Z hp^j):PS p) := by
    change (↑(Units.map (toP p).toMonoidHom (z 2^j)):PS p)=_
    rw [map_zpow,hz]
  change (Int.castRingHom ℤ_[p]) (coeff _ _) = _
  rw [←coeff_map]
  change coeff _ (toP p _) = _
  rw [map_mul (toP p),map_pow (toP p),map_add (toP p),map_one,show toP p X=X from map_X _,ht,
    zpow_mul, zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,Units.val_pow_eq_pow_val,←pow_mul,plus_val]

theorem main_two (p : ℕ) (hp : p.Prime) (hp5 : 5≤p) (r : ℕ) (hr : 1≤r) (n : ℕ) (t : ℤ) :
    (p:ℤ)^(3*r) ∣ coeff (n*p^r) (K 2*((R 2^(t*p^r):Sˣ):S)) -
      coeff (n*p^(r-1)) (K 2*((R 2^(t*p^(r-1)):Sˣ):S)) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let M := p^l
  let L (h : ℕ) := coeff (n*h) (K 2*((R 2^(t*h):Sˣ):S))
  have hL (h : ℕ) : ((L h : ℤ):ℤ_[p])=coeff (n*h) (((plus^n*B3.Z hp5^(t-n):(PS p)ˣ):PS p)^h) := by
    simpa [L] using coeff_two hp5 n h (t-n)
  have hd := cubic_two hp5 n M (t-n)
  let δ := L (p*M)-L M
  have hδ : (p:ℤ_[p])^(3*(l+1)) ∣ (δ:ℤ_[p]) := by
    change _ ∣ ((L (p*M)-L M:ℤ):ℤ_[p])
    rw [Int.cast_sub,hL,hL,show n*(p*M)=p*(n*M) by ring]
    convert hd using 1
    simp only [M,Nat.cast_mul,Nat.cast_pow,←pow_succ',←pow_mul]; ring_nf
  have he : PadicInt.toZModPow (p:=p) (3*(l+1)) (δ:ℤ_[p])=0 := by
    rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]; exact hδ
  rw [map_intCast] at he
  have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd δ (p^(3*(l+1)))).mp he
  simpa only [δ,L,M,←pow_succ',Nat.cast_pow,Nat.succ_sub_one] using hi

theorem taylor_two (p : ℕ) (hp : p.Prime) (hp5 : 5≤p) (r : ℕ) (hr : 1≤r) (n : ℕ) (m : ℤ) :
    (p:ℤ)^(3*r) ∣ a 2 m (n*p^r)-a 2 m (n*p^(r-1)) := by
  rw [repr_taylor,repr_taylor]
  push_cast
  simpa only [mul_assoc] using main_two p hp hp5 r hr n ((m+1)*n)

end
end TheoremB
