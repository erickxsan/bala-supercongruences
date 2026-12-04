import AperyTowerR13Arguments
import AperyTowerR13Partition
import AperyTowerR13Unit

namespace AperyTowerHarmonic
open Finset AperyLiftLocal AperyTowerTriangular OeisA363986Part23
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def ratioLinear (A B D E : R) := -1+(1+A)+(1+B)-D-E
def ratioSquares (A B D E : R) := 1+(1+A)^2+(1+B)^2-D^2-E^2

/-- At proper arguments all Taylor remainders are integral. At x=1 only
the terminating zero of the ratio is prescribed. -/
structure TriangularTaylor (p : ℕ) (A B D E f₂ f₃ : R) (ratio test : R → R) where
  ratioTail : R → R
  testTail : R → R
  ratio_eq : ∀ x : R, (p:R)∣x → ratio x=1+ratioLinear A B D E*x+x^2*ratioTail x
  test_eq : ∀ x : R, (p:R)∣x → test x=f₂*x^2+f₃*x^3+x^4*testTail x
  rational_eq : ∀ x : R, (p:R)∣x →
    ratio x*((1+x*D)*(1+x*E))=(1+x*(-1))*(1+x*(1+A))*(1+x*(1+B))
  last : ratio 1=0

theorem unit_ratio_prefix (f : localRat p →+* R) (a l : ℕ)
    (prec : (p:R)^(3*(a+1)+1)=0) {A B D E f₂ f₃ : R} {ratio test : R → R}
    (T : TriangularTaylor p A B D E f₂ f₃ ratio test) :
    before (fun i => ratio ((p:R)^(a+1)*f (unitInverse p i))) (p*l)=
      rationalPrefix f a l A B D E := by
  let m := (p:R)^(a+1)
  let x := fun i => m*f (unitInverse p i)
  have dvdx (i : ℕ) : (p:R) ∣ x i := by
    refine ⟨(p:R)^a*f (unitInverse p i),?_⟩
    simp only [x,m,pow_succ',mul_assoc]
  have denom (c : R) : IsUnit (unitPrefix f a l c) := by
    unfold unitPrefix
    apply Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    intro i _
    have h : f (unitInverse p i)*m*c=x i*c := by dsimp [x]; ring
    change IsUnit (1+f (unitInverse p i)*m*c)
    rw [h]
    obtain ⟨u,hu⟩ := dvdx i
    rw [hu,mul_assoc]
    exact (show IsNilpotent ((p:R)*(u*c)) from ⟨_,by rw [mul_pow,prec,zero_mul]⟩).isUnit_one_add
  apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((denom D).mul (denom E))).mpr
  change (∏ i ∈ range (p*l),ratio (x i))*(_*_) = _*_ * _
  simp only [unitPrefix,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simpa only [x,m,mul_comm (f (unitInverse p i))] using T.rational_eq (x i) (dvdx i)

def lowPrefix (f : localRat p →+* R) (a : ℕ) (ratio : R → R) (i : ℕ) :=
  before (fun j => ratio (f (scaleArgument p a j))) (i+1)

theorem low_prefix_data (f : localRat p →+* R) (a : ℕ)
    {A B D E f₂ f₃ : R} {ratio test : R → R} (T : TriangularTaylor p A B D E f₂ f₃ ratio test) :
    let t := p^a
    let x := fun i => f (scaleArgument p a (i+1))
    let G := fun i => if i+1=t then test 1 else f₂+x i*(f₃+x i*T.testTail (x i))
    let V := fun i => if i+1=t then 1 else -ratioLinear A B D E-x i*T.ratioTail (x i)
    let P := lowPrefix f a ratio
    P t=0 ∧ (∀ i < t,(p:R)∣P i-1) ∧
    (∀ i < t,P i-P (i+1)=f (inclusiveArgument p a (i+1))*(P i*V i)) ∧
    (∀ i,i+1<t → (p:R)∣V i+ratioLinear A B D E) ∧
    (∀ i,i+1<t → (p:R)∣G i-f₂) ∧
    (∀ i < t, test (x i)=G i*(f (inclusiveArgument p a (i+1)))^2) ∧
    V (t-1)=1 ∧ G (t-1)=test 1 := by
  intro t x G V P
  have step (i : ℕ) : P (i+1)=P i*ratio (x i) := prod_range_succ ..
  have zero := T.ratio_eq 0 (dvd_zero _)
  simp only [mul_zero,add_zero,zero_pow (by decide : 2≠0),zero_mul] at zero
  have dv (i : ℕ) (hi : i+1<t) : (p:R)∣x i := by
    obtain ⟨u,hu⟩ := scaleArgument_dvd hi
    exact ⟨f u,by simp [x,hu]⟩
  have incl (i : ℕ) (hi : i<t) : f (inclusiveArgument p a (i+1))=x i :=
    congrArg f (scaleArgument_eq a _ (Nat.succ_pos _) hi).symm
  have last (i : ℕ) (hi : i+1=t) : x i=1 := by simp [x,hi,t,scaleArgument_last]
  have n := Nat.sub_add_cancel (pow_pos (Fact.out : p.Prime).pos a)
  change t-1+1=t at n
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      P t = P (t-1)*ratio (x (t-1)) := (congrArg P n.symm).trans (step (t-1))
      _ = 0 := by rw [last _ n,T.last,mul_zero]
  · intro i hi
    induction i with
    | zero => simp [P,lowPrefix,before,zero]
    | succ i ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      obtain ⟨u,hu⟩ := dv i hi
      rw [step,T.ratio_eq _ (dv i hi)]
      refine ⟨v+P i*u*(ratioLinear A B D E+x i*T.ratioTail (x i)),?_⟩
      linear_combination (norm := ring) hv + P i*(ratioLinear A B D E+x i*T.ratioTail (x i))*hu
  · intro i hi
    rw [step,incl i hi]
    rcases (show i+1≤t from hi).eq_or_lt with h|h
    · rw [last i h,T.last,show V i=1 from by simp [V,h]]; ring
    · rw [T.ratio_eq _ (dv i h),show V i=_ from if_neg h.ne]; ring
  · intro i hi
    obtain ⟨u,hu⟩ := dv i hi
    rw [show V i=_ from if_neg hi.ne]
    exact ⟨-u*T.ratioTail (x i),by linear_combination (norm := ring) -(T.ratioTail (x i))*hu⟩
  · intro i hi
    obtain ⟨u,hu⟩ := dv i hi
    rw [show G i=_ from if_neg hi.ne]
    exact ⟨u*(f₃+x i*T.testTail (x i)),by linear_combination (norm := ring) (f₃+x i*T.testTail (x i))*hu⟩
  · intro i hi
    rw [incl i hi]
    rcases (show i+1≤t from hi).eq_or_lt with h|h
    · rw [show G i=test 1 from if_pos h,last i h]; ring
    · rw [T.test_eq _ (dv i h),show G i=_ from if_neg h.ne]; ring
  · simp [V,n]
  · simp [G,n]

#print axioms unit_ratio_prefix
#print axioms low_prefix_data
end AperyTowerHarmonic

