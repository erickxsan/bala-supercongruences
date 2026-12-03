import AperyLiftEvaluation
import AperyLiftTelescoping

namespace AperyLiftModel
open AperyLiftEvaluation AperyLiftPolynomial AperyVariation AperyLiftTelescoping

structure Model (A : Type*) where
  a : A
  b : A
  d : A
  e : A
  A' : A
  B : A
  K : A
  det : A
  di : A
  l : A
  W : A
  u : A
  J : A
  gd : A
  fd : A
  gam : A
  num : A
  G : A
  F : A
  bstar : A
  main : A
  aux : A

section
variable {A : Type*} [Add A] [Sub A] [Neg A] [Mul A] [∀ n : ℕ, OfNat A n]
def model (m s w h g z : A) : Model A :=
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
  let gd := gamma m h g (a-d)*gamma m h g (b-e)
  let G := gam*invOne gd
  let num := (m+a)*(m+b)
  let fd := (2*m+a-1)*(2*m+b-1)*gamma m h g d*gamma m h g e
  let F := num*gam*invOne fd
  let bstar := -3+5*m
  let main := 1+num*(2*m*h+(m+a+b-d-e)*z)
  let aux := invOne ((1+d)*(1+e))-10*a*b
  ⟨a,b,d,e,A',B,K,det,di,l,W,u,J,gd,fd,gam,num,G,F,bstar,main,aux⟩

def checkValue (V : Vars A) (i : ℕ) : A :=
  let m := V.m
  let s := V.s
  let x := model m s V.w V.h V.g V.z
  let R := -x.bstar-x.K*x.u
  let j := x.K*x.J
  let aux := (1+x.d)*(1+x.e)
  match i with
  | 0 => x.det*x.di-1
  | 1 => x.A'*x.B*invOne (x.A'*x.B)-1
  | 2 => x.gd*invOne x.gd-1
  | 3 => x.fd*invOne x.fd-1
  | 4 => aux*invOne aux-1
  | 5 => R*x.num*m*s
  | 6 => R*x.num*s*s
  | 7 => j*x.num*m
  | 8 => j*x.num*s
  | _ => j*m
end

private def vars : Vars Expr :=
  ⟨.mon {m:=1},.mon {s:=1},.mon {w:=1},.mon {h:=1},.mon {g:=1},.mon {z:=1}⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem normalize_checks (i : ℕ) (hi : i<10) :
    compact (expand (checkValue vars i))=[] := by interval_cases i <;> decide +kernel

variable {R : Type*} [CommRing R]

private theorem eval_add (V : Vars R) (a b : Expr) : eval V (a+b)=eval V a+eval V b := rfl
private theorem eval_mul (V : Vars R) (a b : Expr) : eval V (a*b)=eval V a*eval V b := rfl
private theorem eval_neg (V : Vars R) (a : Expr) : eval V (-a) = -eval V a := by change ((-1:ℤ):R)*_= _; simp
private theorem eval_sub (V : Vars R) (a b : Expr) : eval V (a-b)=eval V a-eval V b := by
  change eval V a+eval V (-b)=_; rw [eval_neg,sub_eq_add_neg]
private theorem eval_square (V : Vars R) (a : Expr) : eval V (square a)=square (eval V a) := rfl
private theorem eval_inv (V : Vars R) (a : Expr) : eval V (invOne a)=invOne (eval V a) := by
  simp only [invOne,eval_add,eval_mul,eval_sub,show eval V (1:Expr)=(1:R) from by change ((1:ℤ):R)=_; norm_num]
private theorem eval_gamma (V : Vars R) (m h g x : Expr) :
    eval V (gamma m h g x)=gamma (eval V m) (eval V h) (eval V g) (eval V x) := by
  simp only [gamma,eval_mul,eval_sub,eval_square,show eval V (1:Expr)=(1:R) from by change ((1:ℤ):R)=_; norm_num]

set_option maxHeartbeats 2000000 in
theorem checks (V : Vars R) (v : Valid V) (i : ℕ) (hi : i<10) : checkValue V i=0 := by
  have ok := congrArg (ev V) (normalize_checks i hi)
  rw [ev_compact,expand_sound V v,ev_nil] at ok
  have leaves : (eval V vars.m,eval V vars.s,eval V vars.w,eval V vars.h,eval V vars.g,eval V vars.z) =
      (V.m,V.s,V.w,V.h,V.g,V.z) := by simp [vars,eval,basis]
  simp only [Prod.mk.injEq] at leaves
  obtain ⟨hm,hs,hw,hh,hg,hz⟩ := leaves
  have c1 : eval V (1:Expr)=(1:R) := by change ((1:ℤ):R)=_; norm_num
  have c2 : eval V (2:Expr)=(2:R) := by change ((2:ℤ):R)=_; norm_num
  have c3 : eval V (3:Expr)=(3:R) := by change ((3:ℤ):R)=_; norm_num
  have c5 : eval V (5:Expr)=(5:R) := by change ((5:ℤ):R)=_; norm_num
  interval_cases i <;> simpa only [checkValue,model,eval_mul,eval_add,eval_sub,eval_neg,eval_inv,
    eval_square,eval_gamma,hm,hs,hw,hh,hg,hz,c1,c2,c3,c5] using ok

theorem coordinates (V : Vars R) :
    let x := model V.m V.s V.w V.h V.g V.z
    x.a=qa V.w V.s ∧ x.b=qb V.w V.s ∧ x.d=qd V.w V.s ∧ x.e=qe V.w V.s := by
  dsimp only [model,qa,qb,qd,qe,square]
  repeat' apply And.intro
  all_goals first | trivial | ring

theorem cramer (V : Vars R) :
    let x := model V.m V.s V.w V.h V.g V.z
    let c := certificate V.m x.A' x.B x.d x.e
    x.det=c.det ∧ x.l=c.l*x.di ∧ x.W=c.w*x.di ∧ x.u=c.u*x.di ∧ x.J=c.rem*x.di := by
  intro x c
  have aux (m A B d e di : R) :
      let S := A+B-m-d-e
      let T := A*B-m*(A+B)-d*e
      let C := -(m*A*B)
      let P := T-S*(d+e)
      let Q := C-S*d*e
      let det := (1-m)*(S*Q-T*P)
      let l := (Q-(1-2*m)*P)*di
      let W := (S*(1-2*m)-T)*di
      let c := certificate m A B d e
      det=c.det ∧ l=c.l*di ∧ W=c.w*di ∧ -((1+S)*W)=c.u*di ∧ m*(l*A*B-det*di)=c.rem*di := by
    dsimp only [certificate]
    simp only [←neg_mul]
    repeat' apply And.intro
    all_goals first | trivial | ring
  exact aux V.m x.A' x.B x.d x.e x.di

#print axioms checks
end AperyLiftModel
