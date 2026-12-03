"""Generate kernel-checked sparse integer identities for the contiguity operator."""
from pathlib import Path
from contiguous_check import P,n,k,w,s,cof,J,K
from itertools import count

tables={}
def poly(p):
    key=tuple(sorted(p.items()))
    if key not in tables:
        tables[key]='p'+str(len(tables))
    return tables[key]

def tableprint(key,name):
    cells=[f'(⟨{i},{j},{w},{s}⟩,{z})' for (i,j,w,s),z in key]
    return f'private def {name} : Poly := ['+',\n  '.join(','.join(cells[i:i+5]) for i in range(0,len(cells),5))+']\n'

public=dict(zip(('c0','c1','c2','U','V','W'),cof))
public.update(j3=J.coeff(3,3),k3=K.coeff(3,3))
for z in public.values():poly(z)
certs={}
ids=count()
proofs=[]

class Expr:
    def __init__(self,name,p,t=None):
        self.name=name; self.p=p; self.t=t or name
    def op(self,y,op):
        if isinstance(y,int): y=literal(y)
        z={'+':P.__add__,'-':P.__sub__,'*':P.__mul__}[op](self.p,y.p)
        pid=poly(z)
        new='x'+str(next(ids))
        kind={'+':'add','-':'sub','*':'mul'}[op]
        l,r=poly(self.p),poly(y.p)
        key=kind,l,r,pid
        if key not in certs:
            certs[key]='check'+str(len(certs))
        code.append(f'  let {new} : R := {self.t}{op}{y.t}')
        tail=' hw hs' if op=='*' else ''
        code.append(f'  have h{new} : {new} = ev n k w s {pid} :=\n    '+'(congrArg₂ (· '+op+' ·) '+self.h+' '+y.h+').trans\n      '+
                    f'(checked_{kind} {l} {r} {pid} {certs[key]} n k w s{tail})')
        z=Expr(new,z);z.h='h'+new
        return z
    def __add__(self,y):return self.op(y,'+')
    def __sub__(self,y):return self.op(y,'-')
    def __mul__(self,y):return self.op(y,'*')
    __radd__=__add__
    __rmul__=__mul__
    def __pow__(self,j):
        z=self
        for _ in range(j-1):z=z*self
        return z

def leaf(name,p,t=None):
    z=Expr(name,p,t);z.h='leaf_'+name
    if name in public:
        code.append(f'  have {z.h} : {z.t} = ev n k w s {poly(p)} := ev_without_k _ (by decide) _ _ _ _')
    else:
        code.append(f'  have {z.h} : {z.t} = ev n k w s {poly(p)} := by simp [{poly(p)},ev,mon]')
    return z

def literal(i):
    if i not in literals:
        literals[i]=leaf('lit'+str(i),P.const(i),str(i))
    return literals[i]

def begin():
    global code,literals,ex
    code=[];literals={}
    ex={name:leaf(name,v) for name,v in zip(('n','k','w','s'),(n,k,w,s))}

def named(name):
    if name not in ex: ex[name]=leaf(name,public[name],f'({name} n w s)')
    return ex[name]

def params():
    N,X,W,S=[ex[z] for z in ('n','k','w','s')]
    A=S*(W-W**2);B=S*(W**4-W**3)
    return N,X,W,S,A,B,B-S*(W**2-W**4),A-S*(W**3-W)

def done(title,body,x,y):
    assert x.p==y.p
    proofs.append(f'theorem {title} (n k w s : R) (hw : phi w=0) (hs : s^5=0) :\n{body} := by\n'+'\n'.join(code)+f'\n  have result := {x.h}.trans {y.h}.symm\n'+'  simp only ['+','.join(line.split()[1] for line in code if line.startswith('  let '))+'] at result\n  dsimp only [qa,qb,qd,qe,AperyContiguous.D,AperyContiguous.Bden,AperyContiguous.top,AperyContiguous.bottom]\n  linear_combination (norm := ring) result\n')

begin()
N,X,W,S,A,B,D,E=params()
c0,c1,c2,U,V,L=map(named,('c0','c1','c2','U','V','W'))
baseD=(X-N-1)*(X+N+A)*(X+N+B); baseN=X*(X+D)*(X+E)
top=(X+N+1+A)*(X+N+1+B)*(X+N+A)*(X+N+B); bot=(X-N)*(X-N-1)
def pol(x):return c0+c1*x+c2*(x*x)
lhs=baseD*pol(X+1)-baseN*pol(X)
rhs=U*top+V*baseD+L*bot
done('wz_identity','''    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    let P := fun t : R => c0 n w s+c1 n w s*t+c2 n w s*(t*t)
    AperyContiguous.D n a b k*P (k+1)-AperyContiguous.Bden d e k*P k =
    U n w s*AperyContiguous.top n a b k + V n w s*AperyContiguous.D n a b k+
    W n w s*AperyContiguous.bottom n k''',lhs,rhs)

# These two identities remove every division from fourth-order normalization.
for is_middle in (True,False):
    begin()
    N,X,W,S,A,B,D,E=params()
    U,V,L=map(named,('U','V','W'))
    A4,F4=literal(10)-15*(W**2+W**3),10*(W**2+W**3)-10
    den=N**2*(N+1)**4
    mid=11*N*(N+1)+3
    H=U*(N+1+A-D)*(N+1+B-E)*(N+A-D)*(N+B-E)
    H0=5*N**5*(N+1)**6
    if is_middle:
        coeff=(N+1)*V*(N+A-D)*(N+B-E)
        correction=(N+1)**2*coeff+mid*H
        c3=named('j3')
        cf4=F4*(N**2+(N+1)**2)*(N+1)**2+A4*N**2*mid
        what='middle'
    else:
        coeff=N*(N+1)*L
        correction=(N+1)**2*coeff+N**2*H
        c3=named('k3')
        cf4=A4*N**4-5*(N+1)**4
        what='lower'
    lhs=den*H0*correction
    rhs=H*(den*c3*(S**3)+H0*cf4*(S**4))
    factor='((n+1)^2*((n+1)*V n w s*(n+a-d)*(n+b-e))+(11*n*(n+1)+3)*h)' if is_middle else '((n+1)^2*(n*(n+1)*W n w s)+n^2*h)'
    num='((10*(w^2+w^3)-10)*(n^2+(n+1)^2)*(n+1)^2+(10-15*(w^2+w^3))*n^2*(11*n*(n+1)+3))' if is_middle else '((10-15*(w^2+w^3))*n^4-5*(n+1)^4)'
    body='''    let a := qa w s
    let b := qb w s
    let d := qd w s
    let e := qe w s
    let h := U n w s*(n+1+a-d)*(n+1+b-e)*(n+a-d)*(n+b-e)
    let h0 := 5*n^5*(n+1)^6
    let den := n^2*(n+1)^4
    den*h0*'''+factor+' = h*(den*'+('j3' if is_middle else 'k3')+' n w s*s^3+h0*'+num+'*s^4)'
    # ring-only changes between syntactic repeated powers and the stated expressions.
    code.append(f'  change {lhs.t} = {rhs.t}' if False else '  dsimp only')
    # Use a final ring normalization instead of relying on definitional reduction of powers.
    proofs.append(f'theorem {what}_identity (n k w s : R) (hw : phi w=0) (hs : s^5=0) :\n'+body+' := by\n'+
                  '\n'.join(code)+f'\n  have result := {lhs.h}.trans {rhs.h}.symm\n'+
                  '  simp only ['+','.join(line.split()[1] for line in code if line.startswith('  let '))+'] at result\n'+
                  '  dsimp only [qa,qb,qd,qe]\n  ring_nf at result ⊢\n  exact result\n')

out=Path(__file__).resolve().parent.parent
basis='import AperyPolynomialCheck\nnamespace AperyContiguousCert\nopen AperyPolynomialCheck\n'
data=[basis,'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n']
for key,name in tables.items(): data.append(tableprint(key,name).replace('private def','def'))
(out/'AperyContiguousTables.lean').write_text(''.join(data)+'end AperyContiguousCert\n',encoding='utf-8')
chunks=[]
for j in range(0,len(certs),12):
    name_ch='AperyContiguousChecks'+str(j//12)
    chunks.append(name_ch)
    checks=['import AperyContiguousTables\nnamespace AperyContiguousCert\nopen AperyPolynomialCheck\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n']
    for (kind,l,r,z),name in list(certs.items())[j:j+12]:
        expr={'add':f'({l}++{r})','sub':f'({l}++neg {r})','mul':f'(mul {l} {r})'}[kind]
        checks.append(f'theorem {name} : check {expr} {z} = true := by decide +kernel\n')
    (out/(name_ch+'.lean')).write_text(''.join(checks)+'end AperyContiguousCert\n',encoding='utf-8')
(out/'AperyContiguousData.lean').write_text(''.join(f'import {name}\n' for name in chunks),encoding='utf-8')
doc=['import AperyContiguousData\nimport AperyContiguous\nnamespace AperyContiguousCert\nopen AperyVariation AperyPolynomialCheck\nvariable {R : Type*} [CommRing R]\nset_option maxRecDepth 100000\nset_option maxHeartbeats 3000000\n']
for name,z in public.items():
    doc.append(f'def {name} (n w s : R) := ev n 0 w s {poly(z)}\n')
doc.extend(proofs)
doc.append('#print axioms wz_identity\n#print axioms middle_identity\n#print axioms lower_identity\nend AperyContiguousCert\n')
(out/'AperyContiguousCert.lean').write_text('\n'.join(doc),encoding='utf-8')
print(len(tables),'tables;',len(certs),'arithmetic checks')
