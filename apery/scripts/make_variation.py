"""Integer polynomial witnesses for the left endpoint of the Apéry deformation."""
from pathlib import Path


def clean(f):
    return {ij:c for ij,c in f.items() if c}

def add(*fs):
    ans={}
    for f in fs:
        for ij,c in f.items():
            ans[ij]=ans.get(ij,0)+c
    return clean(ans)

def neg(f):
    return {ij:-c for ij,c in f.items()}

def prod(*fs):
    a={(0,0):1}
    for f in fs:
        b={}
        for (j,i),x in a.items():
            for (k,l),y in f.items():
                ij=j+k,i+l
                b[ij]=b.get(ij,0)+x*y
        a=clean(b)
    return a

def c(n):return {(0,0):n}
def w(n):return {(0,n):1}
def s(n):return {(n,0):1}
def q(j):return prod(s(1),add(w(j),neg(w(2*j%5))))
a,b=q(1),q(4)
d,e=add(b,neg(q(2))),add(a,neg(q(3)))
N=prod(add(prod(add(c(2),a),add(c(2),b)),neg(prod(add(c(1),d),add(c(1),e)))),add(c(1),a),add(c(1),b))
D=prod(add(c(1),a,neg(d)),add(c(1),b,neg(e)),add(c(1),d),add(c(1),e))
v=add(w(2),w(3))
Q=add(c(3),prod(add(prod(c(5),v),c(-10)),s(2)),prod(add(c(45),prod(c(30),v)),s(3)),prod(add(prod(c(35),v),c(-20)),s(4)))
err=add(N,neg(prod(D,Q)))
H={(i-5,j):x for (i,j),x in err.items() if i>=5}
low=add(err,neg(prod(s(5),H)))
phi=add(*(w(j) for j in range(5)))
G={}
while low:
    i,j=max(low,key=lambda ij:ij[1])
    assert j>=4
    term={(i,j-4):low[i,j]}
    G=add(G,term)
    low=add(low,neg(prod(term,phi)))

def horner(coeffs,var):
    ans='0'
    for x in reversed(coeffs):
        if ans=='0': ans=x
        elif x=='0': ans=f'({ans}*{var})'
        else: ans=f'({ans}*{var}+{x})'
    return ans

def expression(f):
    return horner([horner([str(f.get((i,j),0)) if f.get((i,j),0)>=0 else f'({f[i,j]})'
                           for j in range(max([0]+[l for (k,l) in f if k==i])+1)],'w')
                   for i in range(max([0]+[k for k,l in f])+1)],'s')

header="""import Mathlib.RingTheory.PowerSeries.Inverse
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
"""
tail="""
  dsimp [numerator,denominator,jet,qa,qb,qd,qe,phi] at *
  linear_combination (norm := ring) FACTOR * hw
end
end AperyVariation
"""
if __name__ == '__main__':
    path=Path(__file__).resolve().parent.parent.joinpath('AperyJet.lean')
    path.write_text(header+'  refine ⟨'+expression(H)+', ?_⟩'+tail.replace('FACTOR',expression(G)),encoding='utf-8')

