"""Verify the integral polynomial certificates for the two right endpoint jets."""
from pathlib import Path
from make_variation import a, b, d, e, v, phi, c, s, add, neg, prod, expression

Q = prod(add(a,neg(e),c(-1)), add(b,neg(d),c(-1)))
K = prod(add(a,neg(d),c(-1)), add(b,neg(e),c(-1)))
E = prod(add(a,c(-1)), add(b,c(-1)))
T = add(prod(a,b),prod(c(-2),add(a,b)),neg(prod(d,e)),d,e,c(3))
A = neg(prod(add(a,b,neg(d),neg(e),c(-1)),T))
B = add(prod(a,b), prod(add(a,b),add(prod(d,e),neg(d),neg(e),c(-1))),
        neg(prod(d,d,e)), neg(prod(d,e,e)), prod(d,d),neg(prod(d,e)),prod(e,e),
        prod(c(2),add(d,e)),c(1))
jet = add(prod(add(prod(c(5),v),c(-10)),s(2)),prod(c(15),v,s(3)),prod(add(prod(c(10),v),c(5)),s(4)))
vanish = add(prod(c(3),Q),neg(A))
resid = add(prod(E,add(vanish,B)),neg(prod(Q,K)),prod(add(A,neg(B),T),a,b),neg(prod(E,Q,jet)))

def witness(f,n):
    hi={(i-n,j):t for (i,j),t in f.items() if i>=n}
    lo=add(f,neg(prod(s(n),hi)))
    g={}
    while lo:
        i,j=max(lo,key=lambda ij:ij[1])
        assert j>=4, lo
        t={(i,j-4):lo[i,j]}
        g=add(g,t)
        lo=add(lo,neg(prod(t,phi)))
    return expression(hi),expression(g)

definitions = """import AperyJet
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
"""
variables = """    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
"""

def theorem(name,statement,f,n):
    hi,g=witness(f,n)
    return (f'\ntheorem {name} (w s : R) (hw : phi w = 0) :\n'+variables+
            f'    ∃ h : R, {statement} = s^{n}*h := by\n  dsimp only\n  refine ⟨'+hi+', ?_⟩\n'+
            '  dsimp [Q,K,E,T,A,B,jet,qa,qb,qd,qe,phi] at *\n'+
            (f'  linear_combination (norm := ring) ({g})*hw\n' if g!='0' else '  ring\n'))

generated=definitions+theorem('second_order','3*Q a b d e - A a b d e',vanish,2)+theorem(
    'fourth_order','E a b * (3*Q a b d e - A a b d e + B a b d e) - Q a b d e*K a b d e + (A a b d e-B a b d e+T a b d e)*a*b - E a b*Q a b d e*jet w s',resid,5)
Path(__file__).resolve().parent.parent.joinpath('AperyEndpointJet.lean').write_text(generated+'\n#print axioms fourth_order\nend AperyEndpoint\n',encoding='utf-8')
