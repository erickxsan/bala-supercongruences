"""Integer polynomial quotients for the initial 7-adic transfer matrix."""
from pathlib import Path


def add(f,g):
    return [(f[i] if i<len(f) else 0)+(g[i] if i<len(g) else 0) for i in range(max(len(f),len(g)))]


def mul(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(g):
            h[i+j]+=x*y
    return h


def mat(t):
    u=add(t,[1])
    return [add(mul([11],mul(t,u)),[3]),mul(t,t),mul(u,u),[0]]


prod=[[1],[0],[0],[1]]
D=[49]
for i in range(7):
    t=[i,7]
    a=mat(t)
    prod=[add(mul(a[2*r],prod[c]),mul(a[2*r+1],prod[c+2])) for r in (0,1) for c in (0,1)]
    if i:
        D=mul(D,mul(t,t))
Q=[]
for a,b in zip(prod,mat([0,1])):
    coeff=add(a,[-c for c in mul(D,b)])
    assert all(c%7**5==0 for c in coeff)
    expr='0'
    for c in reversed(coeff):
        expr=f'(({expr})*t+({c//7**5}))'
    Q.append(expr)
text='''import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace AperyScaleSeven
open Matrix
variable {R : Type*} [CommRing R]

def step (t : R) : Matrix (Fin 2) (Fin 2) R := !![11*t*(t+1)+3, t^2; (t+1)^2, 0]
def quotient (t : R) : Matrix (Fin 2) (Fin 2) R := !!['''+Q[0]+', '+Q[1]+'; '+Q[2]+', '+Q[3]+''']

theorem initial (t : R) :
    '''+' * '.join(f'step (7*t+{i})' for i in reversed(range(7)))+''' =
    (49*'''+'*'.join(f'(7*t+{i})^2' for i in range(1,7))+''') • step t +
      (7:R)^5 • quotient t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [step, quotient, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

#print axioms initial
end AperyScaleSeven
'''
Path(__file__).resolve().parent.parent.joinpath('AperyScaleSeven.lean').write_text(text,encoding='utf-8')

