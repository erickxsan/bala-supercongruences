import Products
namespace TheoremB.Dilog
open PowerSeries A372214.Cyclotomic A372214.Completion A372214.Taylor A372214.Primitive A372214.Framing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "LR" => laurentRing p

lemma chart_endpoint (T : Chart p) (hp : 5≤p) (b L : (PowerSeries (ℤ_[p]))) (hb : theta T.z=b*T.z)
    (hL : theta L=b-expand p (Fact.out : p.Prime).ne_zero b) (hl : constantCoeff L=0) :
    regular T.z^p*expAt hp (-(regular L))=regular (expand p (Fact.out : p.Prime).ne_zero T.z) := by
  let z := T.z
  have cc : constantCoeff z=1 := T.cc
  let U := (isUnit_iff_constantCoeff.mpr (cc ▸ isUnit_one) : IsUnit z).unit
  have hz : HasLD U b := hb
  have hi : constantCoeff (↑U⁻¹:(PowerSeries (ℤ_[p])))=1 := by
    have h := congrArg constantCoeff U.inv_mul
    simpa only [map_mul,map_one,show constantCoeff (U:(PowerSeries (ℤ_[p])))=1 from cc,mul_one] using h
  have hneg : theta (-L)= -b-expand p (Fact.out : p.Prime).ne_zero (-b) := by
    rw [show -L=0-L by simp,theta_sub,show theta (0:(PowerSeries (ℤ_[p])))=0 by simpa only [map_zero] using theta_C (0:(ℤ_[p])),hL,map_neg]; ring
  have eq := exponential_ratio hp U⁻¹ hi (-b) (-L) hz.inv hneg (by simp [hl])
  let v := exU p (Fact.out : p.Prime).ne_zero U
  have hE : (U:(PowerSeries (ℤ_[p])))^p*subst (-L) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))=(v:(PowerSeries (ℤ_[p]))) := by
    have he := congrArg (fun F : (PowerSeries (ℤ_[p])) => (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*F) eq
    change (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*(↑U⁻¹:(PowerSeries (ℤ_[p])))^p=(U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*((↑v⁻¹:(PowerSeries (ℤ_[p])))*_) at he
    rw [show (U:(PowerSeries (ℤ_[p])))^p*(v:(PowerSeries (ℤ_[p])))*(↑U⁻¹:(PowerSeries (ℤ_[p])))^p=(v:(PowerSeries (ℤ_[p]))) by rw [mul_right_comm,←mul_pow,U.mul_inv,one_pow,one_mul],
      mul_assoc ((U:(PowerSeries (ℤ_[p])))^p),←mul_assoc (v:(PowerSeries (ℤ_[p]))),v.mul_inv,one_mul] at he
    exact he.symm
  rw [←map_neg,exp_regular hp _ (by simp [hl])]
  change T.z^p*subst (-L) (smallExp hp (p:(ℤ_[p])) (dvd_refl _))=expand p _ T.z at hE
  simpa only [map_mul,map_pow] using congrArg (regular (p:=p)) hE


structure Point (p : ℕ) [Fact p.Prime] extends Chart p where
  b : PS p
  ld : theta z=b*z
  x : laurentRing p

namespace Point
variable (P : Point p) (hp : 5≤p)
def Z : LRˣ := (P.isUnit_z.map regular).unit
def W : LRˣ := P.Z^p
def V : LRˣ := P.W*eUnit hp P.x

theorem Z_val : (P.Z:LR)=regular P.z := IsUnit.unit_spec _

private theorem rateZ : rate (P.Z:LR) (regular P.b) := by
  change euler (regular P.z)=regular P.b*regular P.z
  rw [euler_regular,P.ld,map_mul]

private theorem rateW : rate (P.W:LR) ((p:LR)*regular P.b) := rate_pow P.rateZ p

private theorem unitDen (a : ℕ) (ha : IsUnit (a:ℤ_[p])) (m : ℕ) :
    IsUnit (1-((P.Z:LR)^a)^(p^m)) := by
  apply complete_unit; intro e
  simp only [map_sub,map_one,map_pow]
  exact branch_den_unit P.toChart a ha e m

private theorem denW (a : ℕ) (ha : IsUnit (a:ℤ_[p])) : IsUnit (1-(P.W:LR)^a) := by
  simpa only [W,Units.val_pow_eq_pow_val,←pow_mul,pow_one,Nat.mul_comm a p] using P.unitDen a ha 1

def atom (a : ℕ) (ha : IsUnit (a:ℤ_[p])) (ha0 : 0<a) : Product hp (regular P.b) P.x := by
  let Z := P.Z
  let W := P.W
  let V := P.V hp
  let u := ha.unit
  let d := pole ((W:LR)^a) (P.denW a ha)
  let D := jet a d
  let f := branchFraction P.toChart a ha
  let hW := P.denW a ha
  have hZ : IsUnit (1-(Z:LR)^a) := by simpa only [pow_zero,pow_one] using P.unitDen a ha 0
  have path : expAt hp (term hp 1 (by decide) D P.x)*(1-(W:LR)^a)=1-(V:LR)^a :=
    factor_path hp a W P.x hW
  have hV : IsUnit (1-(V:LR)^a) := path ▸ (eUnit hp _).isUnit.mul hW
  refine { z := hZ.unit, w := hW.unit, v := hV.unit, g := -f 1,
           H := -scalar (↑u⁻¹:ℤ_[p])*f 2, T := -scalar (↑u⁻¹:ℤ_[p])^2*f 3, D := D,
           frob := ?_, path := Units.ext path, mid := ?_, jets := ?_, dH := ?_, dT := ?_ }
  · apply Units.ext
    have h := exp_factor P.toChart hp a ha
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,IsUnit.unit_spec,eUnit,Z,W,Point.W,
      f,Point.Z_val,←pow_mul,Nat.mul_comm a p] using h.symm
  · have h := rate_den (rate_pow P.rateW a) hW
    rw [IsUnit.unit_spec]
    convert h using 1
    change (p:LR)*regular P.b*jet a d 0= -((a:LR)*((p:LR)*regular P.b))*d
    simp only [jet,qval_zero]; ring
  · intro n
    apply diff_jet diff diff_one euler_mul
    exact moebius_diff diff diff_one euler_mul d ((W:LR)^a) _ (pole_spec ..) hW (rate_pow P.rateW a)
  all_goals
    have hi : scalar (↑u⁻¹:ℤ_[p])*(a:LR)=1 := by
      rw [←map_natCast (scalar (p:=p)),←map_mul]
      change scalar ((↑u⁻¹:ℤ_[p])*(u:ℤ_[p]))=1
      rw [u.inv_mul,map_one]
    have h2 := diff_fraction P.toChart a ha0 ha 1 P.b P.ld
    have h3 := diff_fraction P.toChart a ha0 ha 2 P.b P.ld
    change diff (f 2)=_ at h2
    change diff (f 3)=_ at h3
    simp only [←neg_mul,map_neg,show ∀ t y : LR, diff (t*y)=diff t*y+t*diff y from euler_mul,
      pow_two,diff_scalar,mul_zero,add_zero,h2,h3]
    first | linear_combination -(regular P.b*f 1)*hi | linear_combination -(regular P.b*f 2*scalar (↑u⁻¹:ℤ_[p]))*hi

def variableFactor : Product hp (regular P.b) P.x := by
  let D : ℕ → LR := fun n => if n=0 then 1 else 0
  have h : tail hp 1 (by decide) D=var p := by
    apply Subtype.ext
    ext n : 1
    cases n with
    | zero => exact (tail_coeff_lt hp 1 (by decide) D 0 (by decide)).trans (by change 0=coeff 0 (X:PowerSeries LR); simp)
    | succ n =>
      change coeff (n+1) (tailSeries hp 1 _ D)=coeff (n+1) (X:PowerSeries LR)
      rw [tail_coeff_add,coeff_X]
      cases n with
      | zero =>
        have hu : divided hp 1 (by decide) 0=1 := by simpa using divided_spec hp 1 (by decide) 0
        simp [D,hu]
      | succ n => simp [D]
  refine { z := P.Z, w := P.W, v := P.V hp, g := 0, H := 0, T := 0, D := D,
           frob := ?_, path := ?_, mid := ?_, jets := ?_, dH := by simp, dT := by simp }
  · have he : eUnit (p:=p) hp 0=1 := Units.ext (exp_zero hp)
    rw [he,one_mul]; rfl
  · rw [term,h,var_at,V,mul_comm]
  · simpa only [D,if_true,mul_one] using P.rateW
  · intro n
    cases n <;> simp [D,diff_one]

end Point
end
end TheoremB.Dilog
