import Series
namespace TheoremB
open PowerSeries A372214.Framing A372214.Cyclotomic
noncomputable section

private theorem jac_cc (u : Sˣ) : constantCoeff (ld u) = 0 := by
  rw [ld,map_mul,←coeff_zero_eq_constantCoeff_apply,coeff_theta]; simp

private theorem residue (u : Sˣ) (F : S) (n : ℕ) :
    coeff n F = coeff n (into u F*((u:S)^n*(1-ld u))) := by
  rw [into,A372214.Framing.sub_apply]
  exact (substitute_coeff u _ _ _ _ (has_ld u) (param_zero u) (jac_cc u) (param_mul u)).symm

private theorem image_power (u v : Sˣ) (m : ℤ) :
    into u ((Units.map (out u).toMonoidHom v ^ m : Sˣ) : S) = (↑(v^m) : S) := by
  rw [←map_zpow]; exact into_out u _

private theorem shift (u : Sˣ) (n : ℕ) (m : ℤ) :
    (u:S)^n * (↑(u^m):S) = (↑(u^((n:ℤ)+m)):S) := by
  rw [zpow_add]; simp

theorem repr (c : ℤ) (N : ℕ) (M : ℤ) :
    coeff N ((1+X)^N*((z c^M:Sˣ):S)) =
    coeff N (K c*((R c^((N:ℤ)+M):Sˣ):S)) := by
  rw [residue (phi c),map_mul (into _),map_pow (into _),map_add (into _),map_one,into_X,z,image_power,←shift]
  have h : (1+param (phi c))*(phi c:S) = (R c:S) := by
    rw [add_mul,one_mul,param_mul]; change (R c:S)-X+X=_; ring
  rw [←h,mul_pow]; unfold K; ring

private theorem jacobian (c : ℤ) :
    into (R c) (mk 1) * (1-ld (R c)) = K c := by
  have hg := congrArg (into (R c)) (mk_one_mul_one_sub_eq_one ℤ)
  simp only [map_mul,map_sub,map_one,into_X] at hg
  have hφ : (phi c:S) = ((1-param (R c))*(R c:S)) := by
    rw [sub_mul,one_mul,param_mul]; rfl
  have hφ' : theta (phi c:S) = theta (R c:S)-X := by
    change theta ((R c:S)-X)=_; rw [theta_sub,theta_X]
  have hr := has_ld (R c)
  have hp := has_ld (phi c)
  unfold HasLD at hr hp
  apply (phi c).isUnit.mul_right_cancel
  apply (R c).isUnit.mul_right_cancel
  have hx : (R c:S)-(phi c:S)=X := by change _-(_-X)=_; ring
  unfold K
  linear_combination (norm := ring_nf)
    (into (R c) (mk 1)*(1-ld (R c))*(R c:S))*hφ +
    ((1-ld (R c))*(R c:S)^2)*hg +
    (R c:S)*(hp.symm.trans (hφ'.trans (congrArg (· - X) hr))) +
    (R c:S)*hx

theorem repr_taylor (c m : ℤ) (N : ℕ) :
    a c m N = coeff N (K c*((R c^((m+1)*N):Sˣ):S)) := by
  have hs (F : S) : (∑ j ∈ Finset.range (N+1), coeff j F) = coeff N (F * mk 1) := by
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp
  rw [a,hs,residue (R c),map_mul (into _)]
  change coeff N (into (R c) ((Units.map (out (R c)).toMonoidHom (R c) ^ (m*N) : Sˣ):S) * _ * _) = _
  rw [image_power,show (m+1)*(N:ℤ)=N+m*N by ring,←shift,←jacobian]; ring_nf

end
end TheoremB
