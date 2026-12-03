import AperyJet
import Mathlib.Tactic.LinearCombination
namespace AperyEndpoint
open AperyVariation
variable {R : Type*} [CommRing R]

def Q (a b d e : R) := (a-e-1)*(b-d-1)
def K (a b d e : R) := (a-d-1)*(b-e-1)
def E (a b : R) := (a-1)*(b-1)
def T (a b d e : R) := a*b-2*a-2*b-d*e+d+e+3
def A (a b d e : R) := -(a+b-d-e-1)*T a b d e
def B (a b d e : R) := a*b+(a+b)*(d*e-d-e-1)-d^2*e-d*e^2+d^2-d*e+e^2+2*d+2*e+1
def jet (w s : R) := (5*(w^2+w^3)-10)*s^2+15*(w^2+w^3)*s^3+(10*(w^2+w^3)+5)*s^4

theorem partial_fractions (a b d e r : R) :
    K a b d e * Q a b d e * (r+2) =
      A a b d e * ((r+1+d)*(r+1+e)) +
      B a b d e * ((r+a)*(r+b)-(r+1+d)*(r+1+e)) +
      T a b d e * ((r+1)*(r+a)*(r+b)-r*(r+1+d)*(r+1+e)) := by
  dsimp [K,Q,A,B,T]
  ring

theorem second_order (w s : R) (hw : phi w = 0) :
    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    ∃ h : R, 3*Q a b d e - A a b d e = s^2*h := by
  dsimp only
  refine ⟨(((((((((((((-2)*w+2)*w+6)*w+(-6))*w+(-6))*w+6)*w+2)*w+(-2))*w)*w)*w)*w)*s+((((((((-5)*w)*w+10)*w)*w+(-5))*w)*w)*w)), ?_⟩
  dsimp [Q,K,E,T,A,B,jet,qa,qb,qd,qe,phi] at *
  ring

theorem fourth_order (w s : R) (hw : phi w = 0) :
    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    ∃ h : R, E a b * (3*Q a b d e - A a b d e + B a b d e) - Q a b d e*K a b d e + (A a b d e-B a b d e+T a b d e)*a*b - E a b*Q a b d e*jet w s = s^5*h := by
  dsimp only
  refine ⟨((((((((((((((((((((-10)*w+10)*w+30)*w+(-35))*w+(-20))*w+35)*w+(-10))*w+(-5))*w+10)*w+(-5))*w)*w)*w)*w)*w)*w)*w)*s+(((((((((((((((((-15)*w+15)*w+35)*w+(-35))*w+(-25))*w+30)*w+5)*w+(-25))*w+15)*w+5)*w+(-10))*w+10)*w+(-5))*w)*w)*w)*w))*s+(((((((((((((((((-5)*w+5)*w)*w+10)*w+(-5))*w)*w+15)*w+(-40))*w+15)*w+20)*w+(-25))*w)*w+10)*w+(-5))*w+5)*w)*w))*s+(((((((((((((((-5)*w+5)*w+10)*w+20)*w+(-30))*w+(-20))*w+20)*w+15)*w+(-20))*w+(-20))*w+25)*w)*w)*w)*w)), ?_⟩
  dsimp [Q,K,E,T,A,B,jet,qa,qb,qd,qe,phi] at *
  linear_combination (norm := ring) (((((((((((((((((-2)*w+2)*w+7)*w+(-9))*w+2)*w+2)*w+(-12))*w+5)*w+20)*w+(-20))*w+5)*w+(-5))*s+(((((((3*w+(-6))*w+(-6))*w+18)*w)*w+(-15))*w)*w))*s+(((5*w+(-5))*w+(-10))*w+10))*s)*s))*hw

#print axioms fourth_order
end AperyEndpoint
