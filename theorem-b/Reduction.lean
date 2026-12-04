import Family
namespace TheoremB
open PowerSeries A372214.Primitive A372214.Cartier A372214.Framing A372214.Cyclotomic A372214.B3
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Pure (a : ℤ) (hp : 5≤p) : Prop := ∃ d D : PS p,
  HasLD (zP a) d ∧ constantCoeff D=0 ∧ theta (theta D)=d-expand p (Fact.out : p.Prime).ne_zero d ∧
  Integrable p (pureQ (half hp) d D)

theorem cubic_of_pure (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) (h : Pure a hp) (k M : ℕ) (t : ℤ) :
    ((p*M:ℕ):ℤ_[p])^3 ∣
      coeff (p*(k*M)) (((plus^k*(zP (p:=p) a)^t : (PS p)ˣ):PS p)^(p*M)) -
      coeff (k*M) (((plus^k*(zP (p:=p) a)^t : (PS p)ˣ):PS p)^M) := by
  obtain ⟨b,T,hb,hT⟩ := bounded_plus (p:=p) hp
  let A := T-C (constantCoeff T)
  let c := half (p:=p) hp
  have hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b := by
    simpa only [A,theta_sub,theta_C,sub_zero] using hT
  have hAz : constantCoeff A=0 := by simp [A]
  have hP : constantCoeff ((plus:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p])))=1 := by simp [plus_val]
  obtain ⟨d,D,hz,hDz,hD,hQ⟩ := h
  have h0 := (criterion hp c (half_spec hp) plus b A hb hA hP hAz).mpr
    (fun m _ => by rw [plus_diag,plus_diag,sub_self]; exact dvd_zero _)
  have hminus : HasLD (plus*(zP (p:=p) a)⁻¹) (b-d) := by simpa [sub_eq_add_neg] using hb.mul hz.inv
  have hZm : constantCoeff (((zP (p:=p) a)⁻¹:(PowerSeries (ℤ_[p]))ˣ):(PowerSeries (ℤ_[p]))) = 1 := by
    have h := congrArg constantCoeff (zP (p:=p) a).mul_inv
    rw [map_mul,zP_cc,one_mul,map_one] at h
    exact h
  have hm' := (criterion hp c (half_spec hp) _ (b-d) (A-D) hminus
    (by rw [theta_sub,theta_sub,hA,hD,map_sub]; ring)
    (by simp [hP,hZm]) (by simp [hAz,hDz])).mpr
    (fun m hm => by rw [TheoremB.anchorP hp a ha m,sub_self]; exact dvd_zero _)
  let u := plus^k*(zP (p:=p) a)^t
  have hU : HasLD u (C (k:ℤ_[p])*b+C (t:ℤ_[p])*d) := by
    simpa only [map_natCast,map_intCast] using (hb.pow k).mul (hz.zpow t)
  have ccZ : Units.map (constantCoeff (R:=ℤ_[p])).toMonoidHom (zP (p:=p) a) = 1 := by
    apply Units.ext; exact zP_cc a
  have hcc : constantCoeff (u:PS p) = 1 := by
    have ht : constantCoeff ((zP (p:=p) a^t : (PS p)ˣ):PS p)=1 := by
      change (↑(Units.map constantCoeff.toMonoidHom (zP (p:=p) a^t)):ℤ_[p])=1
      rw [map_zpow,ccZ,one_zpow]; rfl
    simp [u,hP,ht]
  apply degree_criterion hp c (half_spec hp) u _ _ hU _ hcc M k
      (polar_integrable k t c b d A D h0 hQ hm')
  simp only [theta_add,theta_scale',hA,hD,map_add,map_mul,expand_C]; ring
  where
    theta_scale' (a : ℤ_[p]) (F : PS p) : theta (C a*F)=C a*theta F := by
      rw [theta_mul,theta_C,zero_mul,zero_add]

private theorem coeff_family (a : ℤ) (k M : ℕ) (t : ℤ) :
    ((coeff (k*M) (K a*((R a^(((k:ℤ)+t)*M):Sˣ):S)) : ℤ) : ℤ_[p]) =
      coeff (k*M) (((plus^k*(zP (p:=p) a)^t : (PS p)ˣ):PS p)^M) := by
  rw [show ((k:ℤ)+t)*M=((k*M:ℕ):ℤ)+t*M by push_cast; ring,←repr]
  have hz : Units.map (liftS p).toMonoidHom (z a)=zP (p:=p) a := rfl
  have ht (j : ℤ) : liftS p ((z a^j:Sˣ):S) = (↑(zP (p:=p) a^j):PS p) := by
    change (↑(Units.map (liftS p).toMonoidHom (z a^j)):PS p)=_
    rw [map_zpow,hz]
  change (Int.castRingHom ℤ_[p]) (coeff _ _) = _
  rw [←coeff_map]
  change coeff _ (liftS p _) = _
  rw [map_mul (liftS p),map_pow (liftS p),map_add (liftS p),map_one,show liftS p X=X from map_X _,ht,
    zpow_mul, zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val,mul_pow,Units.val_pow_eq_pow_val,←pow_mul,plus_val]

theorem main_of_pure (a : ℤ) (ha : 0≤a ∧ a≤3) (p : ℕ) [Fact p.Prime] (hp5 : 5≤p) (h : Pure a hp5) (r : ℕ) (hr : 1≤r) (n : ℕ) (t : ℤ) :
    (p:ℤ)^(3*r) ∣ coeff (n*p^r) (K a*((R a^(t*p^r):Sˣ):S)) -
      coeff (n*p^(r-1)) (K a*((R a^(t*p^(r-1)):Sˣ):S)) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let M := p^l
  let L (h : ℕ) := coeff (n*h) (K a*((R a^(t*h):Sˣ):S))
  have hL (h : ℕ) : ((L h : ℤ):ℤ_[p])=coeff (n*h) (((plus^n*(zP (p:=p) a)^(t-n):(PS p)ˣ):PS p)^h) := by
    simpa [L] using coeff_family a n h (t-n)
  have hd := cubic_of_pure a ha hp5 h n M (t-n)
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

theorem taylor_of_pure (a : ℤ) (ha : 0≤a ∧ a≤3) (p : ℕ) [Fact p.Prime] (hp5 : 5≤p) (h : Pure a hp5) (r : ℕ) (hr : 1≤r) (n : ℕ) (m : ℤ) :
    (p:ℤ)^(3*r) ∣ TheoremB.a a m (n*p^r)-TheoremB.a a m (n*p^(r-1)) := by
  rw [repr_taylor,repr_taylor]
  push_cast
  simpa only [mul_assoc] using main_of_pure a ha p hp5 h r hr n ((m+1)*n)

end
end TheoremB
