import AperyLiftPolynomial

namespace AperyLiftEvaluation
open AperyLiftPolynomial

section Arithmetic
variable {A : Type*} [Add A] [Sub A] [Neg A] [Mul A] [∀ n : ℕ, OfNat A n]

/-- Inverse of an element congruent to one in the ideal (m,s),
whose sixth power vanishes. -/
def invOne (x : A) : A :=
  let y := 1-x
  1+y*(1+y*(1+y*(1+y*(1+y))))

def square (x : A) := x*x

/-- Gamma with h=H₂/(2m) and g=H₄/(4m). -/
def gamma (m h g x : A) := 1-m*h*square x-m*g*square (square x)

def scaled (m s w h g z : A) : A :=
  let a := s*(w-square w)
  let b := s*(square (square w)-square w*w)
  let d := b-s*(square w-square (square w))
  let e := a-s*(square w*w-w)
  let A' := m+a-1
  let B := m+b-1
  let K := (A'-d)*(B-e)
  let S := A'+B-m-d-e
  let T := A'*B-m*(A'+B)-d*e
  let C := -(m*A'*B)
  let P := T-S*(d+e)
  let Q := C-S*d*e
  let det := (1-m)*(S*Q-T*P)
  let di := -invOne (-det)
  let l := (Q-(1-2*m)*P)*di
  let W := (S*(1-2*m)-T)*di
  let u := -((1+S)*W)
  let J := m*(l*A'*B-det*di)
  let gam := gamma m h g a*gamma m h g b
  let G := gam*invOne (gamma m h g (a-d)*gamma m h g (b-e))
  let num := (m+a)*(m+b)
  let F := num*gam*invOne ((2*m+a-1)*(2*m+b-1)*gamma m h g d*gamma m h g e)
  let bstar := -3+5*m
  let main := 1+num*(2*m*h+(m+a+b-d-e)*z)
  let aux := invOne ((1+d)*(1+e))-10*a*b
  let endpoint := G*((-bstar-K*u)*main-K*invOne (A'*B)+K*l+
    K*(u-l-(m-1)*W)*F-K*J*aux)
  Neg.neg (square (1-m)*endpoint)

def digit (m s w h z : A) : A :=
  let v := square w + square w*w
  let bstar := -3+5*m
  square s*(10-5*v) + square s*s*(-(15*v)-(20+10*v)*m) +
    square (square s)*(-((10*v-10-5*bstar)*(1+2*m))-25*(v+11)*m*h+100*m*z)
end Arithmetic

private def vars : Vars Expr :=
  ⟨.mon {m:=1},.mon {s:=1},.mon {w:=1},.mon {h:=1},.mon {g:=1},.mon {z:=1}⟩
private def lhs := scaled vars.m vars.s vars.w vars.h vars.g vars.z
private def rhs := digit vars.m vars.s vars.w vars.h vars.z

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
private theorem normalized : compact (expand (lhs-rhs))=[] := by decide +kernel

variable {R : Type*} [CommRing R]

@[simp] private theorem eval_add' (V : Vars R) (a b : Expr) : eval V (a+b)=eval V a+eval V b := rfl
@[simp] private theorem eval_mul' (V : Vars R) (a b : Expr) : eval V (a*b)=eval V a*eval V b := rfl
@[simp] private theorem eval_nat (V : Vars R) (n : ℕ) : eval V (OfNat.ofNat n : Expr) = (n:R) := Int.cast_natCast n
@[simp] private theorem eval_neg (V : Vars R) (a : Expr) : eval V (-a) = -eval V a := by
  change ((-1:ℤ):R)*_=_
  simp
@[simp] private theorem eval_sub (V : Vars R) (a b : Expr) : eval V (a-b)=eval V a-eval V b := by
  change eval V a+eval V (-b)=_; rw [eval_neg,sub_eq_add_neg]

@[simp] private theorem eval1 (V : Vars R) : eval V (1:Expr)=(1:R) := by change ((1:ℤ):R)=_; norm_num
@[simp] private theorem eval2 (V : Vars R) : eval V (2:Expr)=(2:R) := by change ((2:ℤ):R)=_; norm_num
@[simp] private theorem eval3 (V : Vars R) : eval V (3:Expr)=(3:R) := by change ((3:ℤ):R)=_; norm_num
@[simp] private theorem eval4 (V : Vars R) : eval V (4:Expr)=(4:R) := by change ((4:ℤ):R)=_; norm_num
@[simp] private theorem eval5 (V : Vars R) : eval V (5:Expr)=(5:R) := by change ((5:ℤ):R)=_; norm_num
@[simp] private theorem eval10 (V : Vars R) : eval V (10:Expr)=(10:R) := by change ((10:ℤ):R)=_; norm_num
@[simp] private theorem eval11 (V : Vars R) : eval V (11:Expr)=(11:R) := by change ((11:ℤ):R)=_; norm_num
@[simp] private theorem eval15 (V : Vars R) : eval V (15:Expr)=(15:R) := by change ((15:ℤ):R)=_; norm_num
@[simp] private theorem eval20 (V : Vars R) : eval V (20:Expr)=(20:R) := by change ((20:ℤ):R)=_; norm_num
@[simp] private theorem eval25 (V : Vars R) : eval V (25:Expr)=(25:R) := by change ((25:ℤ):R)=_; norm_num
@[simp] private theorem eval100 (V : Vars R) : eval V (100:Expr)=(100:R) := by change ((100:ℤ):R)=_; norm_num

private theorem eval_square (V : Vars R) (a : Expr) : eval V (square a)=square (eval V a) := rfl
private theorem eval_inverse (V : Vars R) (a : Expr) : eval V (invOne a)=invOne (eval V a) := by
  simp [invOne]
private theorem eval_gamma (V : Vars R) (m h g x : Expr) :
    eval V (gamma m h g x)=gamma (eval V m) (eval V h) (eval V g) (eval V x) := by
  simp [gamma,eval_square]

/-- All coefficients of the lifted two-endpoint polynomial, through degree four.
The weight-four harmonic sum cancels identically. -/
theorem endpoint_jet (V : Vars R) (H : Valid V) :
    scaled V.m V.s V.w V.h V.g V.z = digit V.m V.s V.w V.h V.z := by
  have h := checked V H lhs rhs normalized
  have leaves : (eval V vars.m,eval V vars.s,eval V vars.w,eval V vars.h,eval V vars.g,eval V vars.z) =
      (V.m,V.s,V.w,V.h,V.g,V.z) := by simp [vars,eval,basis]
  simp only [Prod.mk.injEq] at leaves
  obtain ⟨hm,hs,hw,hh,hg,hz⟩ := leaves
  simpa only [lhs,rhs,scaled,digit,eval_add',eval_mul',eval_neg,eval_sub,eval_nat,eval_inverse,
    eval_gamma,eval_square,eval1,eval2,eval3,eval4,eval5,eval10,eval11,eval15,eval20,eval25,eval100,hm,hs,hw,hh,hg,hz,Nat.cast_ofNat] using h

#print axioms endpoint_jet
end AperyLiftEvaluation
