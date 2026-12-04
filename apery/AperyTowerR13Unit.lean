import AperyTowerR13Taylor
import AperyTowerR13Shift
import AperyTowerR13Boundary

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyTowerTriangular OeisA363986Part23

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

private theorem square_interval (f : localRat p →+* R) (b : ℕ) :
    (∑ j ∈ range p, f (unitInverse p (p*b+j))^2) =
      f (squareSum p (p*(b+1)))-f (squareSum p (p*b)) := by
  rw [squareSum,squareSum,Nat.mul_succ,sum_range_add,map_add,add_sub_cancel_left,map_sum]
  simp only [map_pow]

/-- Unit-index contribution at all scales. V is the divided difference
(1-R(x))/x, including its integral value 1 at x=1. -/
theorem unit_contribution (f : localRat p →+* R) (hp : 7≤p) (a : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) (r₁ f₂ f₃ : R) (U F P V : ℕ → R)
    (data : UnitTaylor ((p:R)^(a+1)) r₁ f₂ f₃ (fun i => f (unitInverse p i)) U F)
    (endP : P (p^a)=0) (pref : ∀ i < p^a, (p:R)∣P i-1)
    (parts : ∀ i < p^a, P i-P (i+1)=f (inclusiveArgument p a (i+1))*(P i*V i))
    (prior : ∀ i, i+1 < p^a → (p:R)∣V i+r₁) (lastV : V (p^a-1)=1) :
    let z := f (prefactorDigit hp a)
    (∑ b ∈ range (p^a), P b*∑ j ∈ range p,(∏ k ∈ range (p*b+j),U k)*F (p*b+j)) =
      z*f₂*(-2-((p:R)^a+2)*r₁) := by
  intro z
  let m : R := (p:R)^(a+1)
  let t := p^a
  have zp : z*(p:R)=0 := digit_annihilates_prime f hp a prec
  have nil : m^4=0 := by
    dsimp only [m]; rw [←pow_mul]
    exact pow_eq_zero_of_le (by omega : 3*(a+1)+1≤(a+1)*4) prec
  have kill3 {x y : localRat p} (dv : (p:localRat p)∣x-y) :
      m^3*f x=m^3*f y := by
    obtain ⟨u,hu⟩ := dv
    have h := congrArg f hu
    simp only [map_sub,map_mul,map_natCast] at h
    have vanish : m^3*(p:R)=0 := by dsimp [m]; rw [←pow_mul,←pow_succ,Nat.mul_comm]; exact prec
    linear_combination (norm := ring) m^3*h+f u*vanish
  have zel {x y : R} (dv : (p:R)∣x-y) : z*x=z*y := by
    obtain ⟨u,h⟩ := dv
    linear_combination z*h+u*zp
  let block := fun b => f (squareSum p (p*(b+1)))-f (squareSum p (p*b))
  have row (b : ℕ) : (∑ j ∈ range p,(∏ k ∈ range (p*b+j), U k)*F (p*b+j)) =
      f₂*m^2*block b-3*z*f₂*r₁ := by
    rw [unit_taylor_block nil data,square_interval]
    have sh := shifted_moments hp b
    have cube := kill3 (x:=cubicBlock p b) (y:=0) (by simpa using sh.1)
    have nest := kill3 sh.2
    have digit := nested_moment f hp a prec
    have mc : m^3=(p:R)^(3*(a+1)) := by dsimp [m]; rw [←pow_mul,Nat.mul_comm]
    rw [←mc] at digit
    rw [digit] at nest
    simp only [map_zero,mul_zero,cubicBlock,map_sum,map_pow] at cube
    simp only [nestedBlock,map_sum,map_pow,map_mul] at nest
    dsimp only [block,z] at *
    linear_combination (norm := ring) f₃*cube+f₂*r₁*nest
  simp_rw [row]
  have rep := replace_unit_blocks f hp a P endP (fun i hi =>
    ⟨inclusiveArgument p a (i+1),P i*V i,by simpa only [Nat.cast_succ] using inclusive_value (p:=p) a _ (Nat.succ_pos i) hi,parts i hi⟩)
  obtain ⟨u,hu⟩ := rep
  have err : m^2*(p:R)^(a+2)=0 := by
    dsimp [m]; rw [←pow_mul,←pow_add,show (a+1)*2+(a+2)=3*(a+1)+1 by omega,prec]
  have replace : m^2*(∑ i ∈ range t,P i*block i)=m^2*f (squareSum p p)*(∑ i ∈ range t,P i) := by
    change (∑ i ∈ range t,P i*(block i-f (squareSum p p)))=(p:R)^(a+2)*u at hu
    simp only [mul_sub,sum_sub_distrib,←sum_mul] at hu
    linear_combination (norm := ring) m^2*hu+u*err
  have av := prefix_average P V t endP (fun i hi => by
    have h : (i+1:localRat p)*inclusiveArgument p a (i+1)=(t:localRat p) := by
      apply Subtype.ext
      change ((i:ℚ)+1)*(inclusiveArgument p a (i+1):ℚ)=(t:ℚ)
      rw [inclusive_value _ _ (Nat.succ_pos i) hi]; dsimp [t]; push_cast; field_simp
    have h' := congrArg f h
    simp only [map_mul,map_add,map_one,map_natCast] at h'
    rw [parts i hi,←mul_assoc,h',mul_assoc])
  have sq := square_moment f hp a
  change (p:R)^(2*(a+1))*f (squareSum p p)*(p:R)^a= -2*z at sq
  have m2 : m^2=(p:R)^(2*(a+1)) := by dsimp [m]; rw [←pow_mul,Nat.mul_comm]
  rw [←m2,←Nat.cast_pow] at sq
  change m^2*f (squareSum p p)*(t:R)= -2*z at sq
  rw [av,←mul_assoc,sq] at replace
  have zP (i : ℕ) (hi : i < t) : z*P i=z := by simpa using zel (pref i hi)
  have const : z*(∑ i ∈ range t,P i)=(t:R)*z := by
    rw [mul_sum,sum_congr rfl (fun i hi => zP i (mem_range.mp hi)),sum_const,card_range,nsmul_eq_mul]
  let n := t-1
  have endn : n+1=t := Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos _)
  have S : z*(∑ i ∈ range t,P i*V i)=z*(1-(n:R)*r₁) := by
    rw [mul_sum,sum_congr rfl (fun i hi => by rw [←mul_assoc,zP i (mem_range.mp hi)] :
      ∀ i ∈ range t,z*(P i*V i)=z*V i)]
    rw [show range t=range (n+1) by rw [endn],sum_range_succ,show V n=1 from lastV,mul_one]
    have v (i : ℕ) (hi : i∈range n) : z*V i= -(z*r₁) := by
      have d := prior i (by have := mem_range.mp hi; change i+1 < t; omega)
      have h := zel (x:=V i) (y:=-r₁) (by simpa using d)
      simpa using h
    rw [sum_congr rfl v,sum_const,card_range,nsmul_eq_mul]
    ring
  have separate : (∑ b ∈ range t,P b*(f₂*m^2*block b-3*z*f₂*r₁)) =
      f₂*m^2*(∑ b ∈ range t,P b*block b)-3*z*f₂*r₁*(∑ b ∈ range t,P b) := by
    simp only [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [separate]
  change _ = z*f₂*(-2-((p:R)^a+2)*r₁)
  rw [←Nat.cast_pow]
  change _ = z*f₂*(-2-((t:R)+2)*r₁)
  have ncast : (n:R)+1=(t:R) := by simpa only [Nat.cast_succ] using congrArg (fun k : ℕ => (k:R)) endn
  linear_combination (norm := ring) f₂*replace-2*f₂*S-3*f₂*r₁*const+2*z*f₂*r₁*ncast

#print axioms unit_contribution
end AperyTowerHarmonic
