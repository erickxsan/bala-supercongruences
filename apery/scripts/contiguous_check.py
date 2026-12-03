"""Exact WZ minor computation in Z[n,k,w,s]/(Phi_5(w),s^5)."""
from functools import lru_cache

class P(dict):
    @staticmethod
    def const(value):
        return P({(0,0,0,0):value}) if value else P()
    def __add__(a,b):
        if isinstance(b,int): b=P.const(b)
        c=P(a)
        for key,x in b.items():
            c[key]=c.get(key,0)+x
            if not c[key]: del c[key]
        return c
    __radd__=__add__
    def __neg__(a): return P({key:-x for key,x in a.items()})
    def __sub__(a,b): return a+-b
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if isinstance(b,int): b=P.const(b)
        c=P()
        for (i,j,w,s),x in a.items():
            for (ii,jj,ww,ss),y in b.items():
                if s+ss>=5: continue
                h=(w+ww)%5
                for t,z in ([(h,1)] if h<4 else [(t,-1) for t in range(4)]):
                    key=(i+ii,j+jj,t,s+ss)
                    c[key]=c.get(key,0)+z*x*y
        return P({key:x for key,x in c.items() if x})
    __rmul__=__mul__
    def __pow__(a,j):
        out=P.const(1)
        for _ in range(j): out=out*a
        return out
    def coeff(a,dim,j):
        out=P()
        for key,x in a.items():
            if key[dim]==j:
                index=list(key); index[dim]=0
                out[tuple(index)]=x
        return out

def var(i):
    key=[0]*4; key[i]=1
    return P({tuple(key):1})

n,k,w,s=map(var,range(4))
a,b=s*(w-w**2),s*(w**4-w**3)
d,e=b-s*(w**2-w**4),a-s*(w**3-w)
v=w**2+w**3
D=(k-n-1)*(k+n+a)*(k+n+b)
N=k*(k+d)*(k+e)
top=(k+n+1+a)*(k+n+1+b)*(k+n+a)*(k+n+b)
bot=(k-n)*(k-n-1)
columns=[D*(k+1)**i-N*k**i for i in range(3)]+[-top,-D,-bot]
matrix=[[col.coeff(1,i) for col in columns] for i in range(5)]

@lru_cache(maxsize=None)
def minor(rows,cols):
    if not rows: return P.const(1)
    return sum((-1)**j*matrix[rows[0]][c]*minor(rows[1:],cols[:j]+cols[j+1:])
               for j,c in enumerate(cols))

cof=[(-1)**j*minor(tuple(range(5)),tuple(i for i in range(6) if i!=j)) for j in range(6)]
assert not sum(c*x for c,x in zip(columns,cof))
c0,c1,c2,U,V,W=cof
H=U*(n+1+a-d)*(n+1+b-e)*(n+a-d)*(n+b-e)
M=(n+1)*V*(n+a-d)*(n+b-e)
L=n*(n+1)*W
mid=11*n*(n+1)+3
J=(n+1)**2*M+mid*H
K=(n+1)**2*L+n**2*H
assert all(not z.coeff(3,i) for z in (J,K) for i in range(3))
H0,H1=H.coeff(3,0),H.coeff(3,1)
assert H0==5*n**5*(n+1)**6
A4,F4=10-15*v,10*v-10
den=n**2*(n+1)**4
assert den*(H0*J.coeff(3,4)-H1*J.coeff(3,3)) == H0**2*(F4*(n**2+(n+1)**2)*(n+1)**2+A4*n**2*mid)
assert den*(H0*K.coeff(3,4)-H1*K.coeff(3,3)) == H0**2*(-5*(n+1)**4+A4*n**4)

if __name__=='__main__':
    print('six signed minors, three initial coefficients, both fourth-order identities: exact')
    print('monomial counts:',*[len(z) for z in cof])
