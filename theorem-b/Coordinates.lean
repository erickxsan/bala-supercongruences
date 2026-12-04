import Polylog

namespace TheoremB
open PowerSeries A372214.Cyclotomic A372214.Cartier A372214.Primitive A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unit_of_coprime (a : ℕ) (ha : a.Coprime p) : IsUnit (a:ℤ_[p]) :=
  unit_of_not_dvd ((Fact.out : p.Prime).coprime_iff_not_dvd.mp ha.symm)

private theorem two_unit (hp : 5≤p) : IsUnit (2:ℤ_[p]) := by
  exact_mod_cast padic_unit_of_lt (p:=p) (k:=2) (by decide) (by omega)

theorem shift_unit (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) :
    IsUnit (((a:ℤ_[p])-1)+2) := by
  have h (j : ℕ) (hj : 0<j) (hj' : j<p) := padic_unit_of_lt (p:=p) hj hj'
  obtain ⟨hl,hu⟩ := ha
  interval_cases a <;> norm_num <;> first
    | exact_mod_cast h 2 (by decide) (by omega)
    | exact_mod_cast h 3 (by decide) (by omega)
    | exact_mod_cast h 4 (by decide) (by omega)

def symRoot (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) : (PS p)ˣ :=
  (show IsUnit (Symmetric.w ((a:ℤ_[p])-1) (two_unit hp) (shift_unit a ha hp)) by
    apply isUnit_iff_constantCoeff.mpr
    rw [Symmetric.cc_w]; exact isUnit_one).unit

theorem symRoot_val (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) :
    (symRoot a ha hp:PS p)=Symmetric.w ((a:ℤ_[p])-1) (two_unit hp) (shift_unit a ha hp) := rfl

theorem symRoot_cc (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) :
    constantCoeff (symRoot a ha hp:PS p)=1 := by rw [symRoot_val,Symmetric.cc_w]

def symChart (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) : Dilog.Chart p where
  z := (symRoot a ha hp : PS p)^2
  cc := by rw [map_pow,symRoot_cc,one_pow]
  lin := by rw [symRoot_val,←Symmetric.z,Symmetric.linear_z]; exact shift_unit a ha hp
  symmetry := by
    rw [map_pow,←mul_pow,show rescale (-1) (symRoot a ha hp:PS p)*(symRoot a ha hp:PS p)=1 from
      by rw [symRoot_val,Symmetric.symmetry],one_pow]

theorem z_equation_general (a : ℤ) : X*((z a:S)^2+C (a-1)*(z a:S)+1)=(z a:S)-1 := by
  apply into_inj (phi a)
  have hz : into (phi a) (z a:S)=(R a:S) := into_out _ _
  have hC : into (phi a) (PowerSeries.C a)=C a := by rw [into,A372214.Framing.sub_apply,subst_C]; rfl
  simp only [map_mul,map_pow,map_sub,map_add,map_one,into_X,hz,hC]
  apply (phi a).isUnit.mul_right_cancel
  have h := R_spec a
  have ht := param_mul (phi a)
  have hφ : (phi a:S)=(R a:S)-X := rfl
  linear_combination ((R a:S)^2+(C a-1)*(R a:S)+1)*ht - ((R a:S)-1)*hφ - (R a:S)*h

theorem sym_frame (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) :
    framed (symRoot a ha hp)^2=zP a := by
  let W := symRoot (p:=p) a ha hp
  let d := (a:ℤ_[p])-1
  let Z := ((framed W)^2:(PS p)ˣ)
  have h : X*((W:PS p)^4+C d*(W:PS p)^2+1)=((W:PS p)^2-1)*(W:PS p) := by
    simpa only [W,symRoot_val,Symmetric.z,←pow_mul] using Symmetric.branch d (two_unit hp) (shift_unit a ha hp)
  have he : X*((Z:PS p)^2+C d*(Z:PS p)+1)=(Z:PS p)-1 := by
    apply into_inj W
    have hC : into W (C d)=C d := by rw [into,A372214.Framing.sub_apply,subst_C]; rfl
    simp only [Z,Units.val_pow_eq_pow_val,map_mul,map_pow,map_add,map_sub,map_one,into_X,hC,val_framed,into_out]
    apply W.isUnit.mul_right_cancel
    rw [mul_right_comm,param_mul,←pow_mul]
    exact h
  have e := congrArg (liftS p) (z_equation_general a)
  simp only [liftS,map_mul,map_pow,map_add,map_sub,map_one,map_X,map_C] at e
  apply Units.ext
  change (Z:PS p)=(zP (p:=p) a:PS p)
  change X*((zP (p:=p) a:PS p)^2+(C (a:ℤ_[p])-1)*(zP (p:=p) a:PS p)+1)=(zP (p:=p) a:PS p)-1 at e
  have hu : IsUnit (1-X*((Z:PS p)+(zP (p:=p) a:PS p)+C d)) := isUnit_iff_constantCoeff.mpr (by simp)
  apply hu.mul_right_cancel
  simp only [d,map_sub,map_one] at he ⊢
  linear_combination e-he

theorem sym_bounded (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) :
    Bounded ((symRoot a ha hp)^2) := by
  let W := symRoot (p:=p) a ha hp
  have h := bounded_zP a ha hp
  rw [←sym_frame a ha hp] at h
  have hw := bounded_unframe hp (bounded_sqrt hp h) (symRoot_cc a ha hp)
  simpa only [pow_two] using bounded_mul hw hw

end
end TheoremB
