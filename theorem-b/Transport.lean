import Coordinates
namespace TheoremB
open PowerSeries A372214.Cyclotomic A372214.Cartier A372214.Primitive A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem pure_of_symmetric (a : ℤ) (ha : 0≤a ∧ a≤3) (hp : 5≤p) (b A : PS p)
    (hb : theta (symChart a ha hp).z=b*(symChart a ha hp).z)
    (hAz : constantCoeff A=0)
    (hA : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hs : Integrable p (pureQ (half hp) b A)) : Pure a hp := by
  let W := symRoot (p:=p) a ha hp
  let c := half (p:=p) hp
  let bW := C c*b
  let AW := C c*A
  have hc : 2*c=1 := half_spec hp

  have hQ : Integrable p (pureQ c bW AW) := by
    rw [show pureQ c bW AW=_ from scaled_pure c c b A]
    exact integrable_scale _ hs
  have hθ : theta (theta AW)=bW-expand p (Fact.out : p.Prime).ne_zero bW :=
    scaled_theta c b A hA
  have hw : HasLD W bW := by
    have hh := hb
    change theta ((W:PS p)^2)=b*(W:PS p)^2 at hh
    rw [show (W:PS p)^2=(W:(PowerSeries (ℤ_[p])))*(W:(PowerSeries (ℤ_[p]))) by rw [pow_two],theta_mul] at hh
    have hC := congrArg C hc
    simp only [map_mul,map_one,map_ofNat] at hC
    change theta (W:(PowerSeries (ℤ_[p])))=bW*(W:(PowerSeries (ℤ_[p])))
    apply W.isUnit.mul_right_cancel
    dsimp only [bW]
    linear_combination C c*hh-theta (W:(PowerSeries (ℤ_[p])))*(W:(PowerSeries (ℤ_[p])))*hC
  have hAW : constantCoeff AW=0 := by simp [AW,hAz]
  have hbd : Bounded W := ⟨bW,AW,hw,hθ⟩
  obtain ⟨B,D,hB,hD⟩ := bounded_framed hp hbd (symRoot_cc a ha hp)
  let T := D-C (constantCoeff D)
  have hT : theta (theta T)=B-expand p (Fact.out : p.Prime).ne_zero B := by
    simpa only [T,theta_sub,theta_C,sub_zero] using hD
  have hTz : constantCoeff T=0 := by simp [T]
  have hx := transport_pure hp c hc W (symRoot_cc a ha hp) bW B AW T hw hB hθ hT hAW hTz hQ
  have hq : Integrable p (pureQ c (C (2:(ℤ_[p]))*B) (C (2:(ℤ_[p]))*T)) := by
    rw [scaled_pure]; exact integrable_scale _ hx
  refine ⟨C (2:ℤ_[p])*B,C (2:ℤ_[p])*T,?_,by simp [hTz],scaled_theta 2 B T hT,hq⟩
  rw [←sym_frame a ha hp,map_ofNat]
  simpa only [W,HasLD,Units.val_pow_eq_pow_val,Nat.cast_ofNat] using hB.pow 2

end
end TheoremB
