import AperyTowerR13Factors

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyTowerTriangular OeisA363986Part23
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- R13 for the full rational ratio and an arbitrary integral test at x=1.
The coefficient multiplying the rescaled first digit contains no height. -/
theorem triangular_digit (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) {A B D E f₂ f₃ : R} {ratio test : R → R}
    (T : TriangularTaylor p A B D E f₂ f₃ ratio test) :
    let r := ratioLinear A B D E
    let w := ratioSquares A B D E
    scaleSum f (a+1) ratio test-scaleSum f a ratio test =
      (p:R)^(3*a)*f (prefactorDigit hp 0)*((-2-3*r)*f₂+(r+w)*test 1) := by
  intro r w
  let m := (p:R)^(a+1)
  let t := p^a
  let x := fun i => f (scaleArgument p a (i+1))
  let P := lowPrefix f a ratio
  let G := fun i => if i+1=t then test 1 else f₂+x i*(f₃+x i*T.testTail (x i))
  let V := fun i => if i+1=t then 1 else -r-x i*T.ratioTail (x i)
  let v := fun i => m*f (unitInverse p i)
  let U := fun i => ratio (v i)
  let Z := fun i => test (v i)
  let H := fun i => ratio (f (scaleArgument p (a+1) i))
  let L := fun i => ratio (f (scaleArgument p a i))
  let high := fun i => test (f (scaleArgument p (a+1) i))
  let low := fun i => test (f (scaleArgument p a i))
  let z := f (prefactorDigit hp a)
  have vz (b : ℕ) : v (p*b)=0 := by simp [v,unitInverse]
  have xm (b : ℕ) : f (scaleArgument p (a+1) (p*b))=f (scaleArgument p a b) := by
    rw [scaleArgument_multiple]
  have xu (b j : ℕ) (hj : 0<j) (lt : j<p) : f (scaleArgument p (a+1) (p*b+j))=v (p*b+j) := by
    simp [v,m,scaleArgument_unit a b j hj lt]
  have zd := T.ratio_eq 0 (dvd_zero _)
  have zf := T.test_eq 0 (dvd_zero _)
  simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),
    zero_pow (by decide : 4≠0),zero_mul] at zd zf
  have part := partition_difference (Fact.out : p.Prime).pos H L U high low Z t
    (fun b => congrArg ratio (xm b)) (fun b => by dsimp [U]; rw [vz,zd])
    (fun b j h l => congrArg ratio (xu b j h l)) (fun b => congrArg test (xm b))
    (fun b => by dsimp [Z]; rw [vz,zf]) (fun b j h l => congrArg test (xu b j h l))
  rw [←pow_succ'] at part
  change scaleSum f (a+1) ratio test-scaleSum f a ratio test=
    (∑ i ∈ range t,P i*test (x i)*(before U (p*(i+1))-1))+
    ∑ i ∈ range t,P i*∑ j ∈ range p,before U (p*i+j)*Z (p*i+j) at part
  obtain ⟨endP,pref,delta,prior,proper,valG,lastV,lastG⟩ := low_prefix_data f a T
  have mult := multiple_contribution f hp a prec A B D E f₂ P G pref proper
  change (∑ i ∈ range t,P i*G i*(f (inclusiveArgument p a (i+1)))^2*
    (rationalPrefix f a (i+1) A B D E-1))=
      z*(((t-1:ℕ):R)*r*f₂+(r+w)*G (t-1)) at mult
  have mv : (∑ i ∈ range t,P i*test (x i)*(before U (p*(i+1))-1))=
      z*(((t-1:ℕ):R)*r*f₂+(r+w)*test 1) := by
    rw [←lastG,←mult]
    apply sum_congr rfl
    intro i hi
    rw [valG i (mem_range.mp hi),unit_ratio_prefix f a (i+1) prec T]
    ring
  have dv (i : ℕ) : (p:R)∣v i := by
    exact ⟨(p:R)^a*f (unitInverse p i),by simp only [v,m,pow_succ',mul_assoc]⟩
  have data : UnitTaylor m r f₂ f₃ (fun i => f (unitInverse p i)) U Z :=
    ⟨fun i => ⟨_,T.ratio_eq _ (dv i)⟩, fun i => ⟨_,T.test_eq _ (dv i)⟩⟩
  have unit := unit_contribution f hp a prec r f₂ f₃ U Z P V data endP pref delta prior lastV
  change (∑ b ∈ range t,P b*∑ j ∈ range p,before U (p*b+j)*Z (p*b+j)) =
      z*f₂*(-2-((p:R)^a+2)*r) at unit
  have hcast : ((t-1:ℕ):R)+1=(p:R)^a := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,t] using
      congrArg (fun k : ℕ => (k:R)) (Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos a))
  have res : z=(p:R)^(3*a)*f (prefactorDigit hp 0) := by
    simp only [z,digit_rescale hp a,map_mul,map_pow,map_natCast]
  rw [part,mv,unit,←res]
  linear_combination (norm := ring) z*r*f₂*hcast

#print axioms triangular_digit
end AperyTowerHarmonic

