import Cartier

namespace TheoremB
open PowerSeries A372214.Primitive A372214.Framing A372214.Cartier A372214.Cyclotomic
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev PS (p : ℕ) [Fact p.Prime] := PowerSeries ℤ_[p]

def degreeJ (k c : ℤ_[p]) (b A : PS p) : PS p :=
  (C k-b)*cut p A+C c*cut p ((theta A)^2)

theorem degree_defect (hp : 5≤p) (c : (ℤ_[p])) (hc2 : 2*c=1) (U : (PowerSeries (ℤ_[p]))ˣ)
    (b A : (PowerSeries (ℤ_[p]))) (hu : HasLD U b) (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (hc : constantCoeff (U:(PowerSeries (ℤ_[p])))=1) (M k : ℕ) :
    ∃ t : (ℤ_[p]), coeff (p*(k*M)) ((U:(PowerSeries (ℤ_[p])))^(p*M))-coeff (k*M) ((U:(PowerSeries (ℤ_[p])))^M) =
      ((p*M:ℕ):(ℤ_[p]))^2*coeff (k*M) ((U:(PowerSeries (ℤ_[p])))^M*degreeJ k c b A) + ((p*M:ℕ):(ℤ_[p]))^3*t := by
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
  have hpcoeff : coeff (p*(k*M)) (P:(PowerSeries (ℤ_[p])))=coeff (k*M) ((U:(PowerSeries (ℤ_[p])))^M) := by
    rw [extP,coeff_expand,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]

  obtain ⟨Tail,hh⟩ := cubic_expansion hp N hN c hc2
  have he : S=1+C N*L+C (N^2*c)*L^2+C (N^3)*subst L Tail := by
    dsimp only [S]
    rw [hh,←coe_substAlgHom ht]
    simp only [map_add,map_mul,map_pow,map_one,substAlgHom_X,coe_substAlgHom,subst_const ht]
  let V := (U:(PowerSeries (ℤ_[p])))^M
  have cutprod (D : (PowerSeries (ℤ_[p]))) : coeff (p*(k*M)) ((P:(PowerSeries (ℤ_[p])))*D)=coeff (k*M) (V*cut p D) := by
    rw [extP,←cut_mul p (Fact.out : p.Prime).ne_zero,coeff_cut]
  have parts := congrArg (coeff (p*(k*M))) (theta_mul (P:(PowerSeries (ℤ_[p]))) A)
  have hpder : theta (P:(PowerSeries (ℤ_[p])))=C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p]))) := hP
  rw [hpder,coeff_theta,map_add,
    show C N*expand p (Fact.out : p.Prime).ne_zero b*(P:(PowerSeries (ℤ_[p])))*A=
      C N*((P:(PowerSeries (ℤ_[p])))*expand p (Fact.out : p.Prime).ne_zero b*A) by ring, coeff_C_mul,
    mul_assoc (P:(PowerSeries (ℤ_[p]))),cutprod,cutprod,cut_mul,cutprod] at parts
  change ((p*(k*M):ℕ):ℤ_[p])*_=N*_+coeff (k*M) (V*cut p L) at parts
  rw [show ((p*(k*M):ℕ):ℤ_[p]) = N*k by simp [N,n]; ring] at parts
  refine ⟨coeff (p*(k*M)) ((P:(PowerSeries (ℤ_[p])))*subst L Tail),?_⟩
  change coeff (p*(k*M)) ((U:(PowerSeries (ℤ_[p])))^n)-coeff (k*M) V=N^2*coeff (k*M) (V*degreeJ k c b A)+N^3*_
  rw [eq,he,←hpcoeff]
  rw [show (P:(PowerSeries (ℤ_[p])))*(1+C N*L+C (N^2*c)*L^2+C (N^3)*subst L Tail) =
    (P:(PowerSeries (ℤ_[p])))+C N*((P:(PowerSeries (ℤ_[p])))*L)+C (N^2*c)*((P:(PowerSeries (ℤ_[p])))*L^2)+C (N^3)*((P:(PowerSeries (ℤ_[p])))*subst L Tail) by ring]
  simp only [map_add,coeff_C_mul]
  rw [cutprod,cutprod]
  have hj : V*degreeJ k c b A=C (k:ℤ_[p])*(V*cut p A)-V*(b*cut p A)+C c*(V*cut p (L^2)) := by
    unfold degreeJ
    dsimp only [L]
    ring
  rw [hj,map_add,map_sub,coeff_C_mul,coeff_C_mul]
  linear_combination -N*parts


theorem degree_criterion (hp : 5 ≤ p) (c : ℤ_[p]) (hc : 2*c=1)
    (U : (PS p)ˣ) (b A : PS p) (hu : HasLD U b)
    (ha : theta (theta A)=b-expand p (Fact.out : p.Prime).ne_zero b)
    (h0 : constantCoeff (U : PS p)=1) (M k : ℕ)
    (hJ : Integrable p (degreeJ k c b A)) :
    ((p*M:ℕ):ℤ_[p])^3 ∣ coeff (p*(k*M)) ((U:PS p)^(p*M))-coeff (k*M) ((U:PS p)^M) := by
  obtain ⟨v,hv⟩ := degree_defect hp c hc U b A hu ha h0 M k
  obtain ⟨W,hW⟩ := hJ
  let V := (U:PS p)^M
  have hV : theta V=(M:PS p)*b*V := hu.pow M
  have parts := congrArg (coeff (k*M)) (theta_mul V W)
  rw [hV,coeff_theta,map_add,show (M:PS p)*b*V*W=C (M:ℤ_[p])*(b*V*W) by simp; ring,coeff_C_mul] at parts
  rw [hv,hW, show (U:PS p)^M*(C (p:ℤ_[p])*theta W)=C (p:ℤ_[p])*(V*theta W) by dsimp [V]; ring, coeff_C_mul]
  refine ⟨(k:ℤ_[p])*coeff (k*M) (V*W)-coeff (k*M) (b*V*W)+v,?_⟩
  simp only [Nat.cast_mul] at *
  linear_combination -((p:ℤ_[p])*M)^2*p*parts

private theorem theta_scale (k : ℤ_[p]) (F : PS p) : theta (C k*F) = C k*theta F := by
  rw [theta_mul,theta_C,zero_mul,zero_add]

theorem polar_identity (k t c : ℤ_[p]) (b d A D : PS p) :
    degreeJ k c (C k*b+C t*d) (C k*A+C t*D) =
      C (k^2)*obstruction c b A +
      C (k*t)*(obstruction c b A+pureQ c d D-obstruction c (b-d) (A-D)) +
      C (t^2)*pureQ c d D := by
  unfold degreeJ obstruction pureQ
  have add (F G : PS p) : cut p (F+G) = cut p F+cut p G := by ext; simp
  rw [theta_add,theta_scale,theta_scale,theta_sub,
    show (C k*theta A+C t*theta D)^2 =
      C (k^2)*(theta A)^2+C (k*t)*(theta A*theta D+theta A*theta D)+C (t^2)*(theta D)^2 by simp only [map_pow,map_mul]; ring,
    show (theta A-theta D)^2 = (theta A)^2+(theta D)^2-(theta A*theta D+theta A*theta D) by ring]
  simp only [add,cut_sub,cut_C_mul]
  simp only [map_pow,map_mul]
  ring

theorem polar_integrable (k t c : ℤ_[p]) (b d A D : PS p)
    (h0 : Integrable p (obstruction c b A)) (h1 : Integrable p (pureQ c d D))
    (hm : Integrable p (obstruction c (b-d) (A-D))) :
    Integrable p (degreeJ k c (C k*b+C t*d) (C k*A+C t*D)) := by
  rw [polar_identity]
  exact integrable_add (integrable_add (integrable_scale _ h0)
    (integrable_scale _ (integrable_sub (integrable_add h0 h1) hm))) (integrable_scale _ h1)

end
end TheoremB
