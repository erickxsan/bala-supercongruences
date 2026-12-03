import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace AperyVariation
open PowerSeries
open scoped PowerSeries

section
variable {R : Type*} [CommRing R]
def phi (w : R) := w^4+w^3+w^2+w+1
def qa (w s : R) := s*(w-w^2)
def qb (w s : R) := s*(w^4-w^3)
def qd (w s : R) := qb w s-s*(w^2-w^4)
def qe (w s : R) := qa w s-s*(w^3-w)
def numerator (w s : R) :=
  ((2+qa w s)*(2+qb w s)-(1+qd w s)*(1+qe w s))*(1+qa w s)*(1+qb w s)
def denominator (w s : R) :=
  (1+qa w s-qd w s)*(1+qb w s-qe w s)*(1+qd w s)*(1+qe w s)
def jet (w s : R) :=
  3+(5*(w^2+w^3)-10)*s^2+(45+30*(w^2+w^3))*s^3+(35*(w^2+w^3)-20)*s^4

theorem jet_identity (w s : R) (hw : phi w = 0) :
    ∃ h : R, numerator w s - denominator w s * jet w s = s^5*h := by
  refine ⟨((((((((((((((((((((((-140)*w+(-140))*w+315)*w+465)*w+455)*w+(-1055))*w+(-915))*w+235)*w+1105)*w+95)*w+(-180))*w+(-320))*w)*w+80)*w)*w)*w)*w)*w)*s+(((((((((((((((((((-120)*w+(-120))*w+270)*w+290)*w+250)*w+(-520))*w+(-670))*w+1080)*w+(-1210))*w+820)*w)*w+70)*w+(-120))*w+(-100))*w+160)*w+(-80))*w)*w)*w))*s+(((((((((((((((((((-20)*w+(-20))*w+45)*w+215)*w+(-55))*w+(-365))*w+95)*w+(-235))*w+705)*w+(-150))*w+(-75))*w+(-215))*w+(-255))*w+410)*w+(-240))*w+240)*w+(-80))*w)*w))*s+(((((((((((((((20*w+(-20))*w+(-25))*w+(-30))*w+205)*w+20)*w+(-45))*w+80)*w+(-305))*w+(-25))*w+(-90))*w+265)*w+(-230))*w+160)*w+20)*w)), ?_⟩
  dsimp [numerator,denominator,jet,qa,qb,qd,qe,phi] at *
  linear_combination (norm := ring) ((((((((((((((((-12)*w+12)*w+25)*w+(-15))*w+45)*w+(-178))*w+148)*w+(-45))*w+40)*w+15)*w+(-65))*w+20)*s+((((((((12*w+(-34))*w+29)*w+(-16))*w+21)*w+7)*w+(-50))*w+55)*w+(-45)))*s+((((12*w+(-19))*w+7)*w+(-10))*w+10))*s)*s) * hw
end
end AperyVariation
