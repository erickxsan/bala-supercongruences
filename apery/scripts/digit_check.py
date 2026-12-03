"""A nonzero first unresolved digit checks the scalar formula independently."""
from fractions import Fraction as F


def run(p,s):
    P = p**s
    N = 5*p*P
    B=[1,3]
    for i in range(1,N):
        q,r=divmod((11*i*(i+1)+3)*B[-1]+i*i*B[-2],(i+1)**2)
        assert not r
        B.append(q)
    # Perturb the genuine plus input at precisely the tested precision.
    c=[0]+[(B[i]+2*B[i-1])//5+P*B[i] for i in range(1,N+1)]
    def J(M,mod):
        def res(f):
            return f.numerator*pow(f.denominator,-1,mod)%mod
        def H(i):
            return res(F(c[p*i]-c[i],(p*i)**2))
        def L(i):
            return res(F(c[i]-(0 if i%p else c[i//p]),i))
        return (H(M)-sum(H(i)*c[M-i] for i in range(1,M))+
                pow(2,-1,mod)*sum(L(i)*L(p*M-i) for i in range(1,p*M)))%mod
    assert all(J(p**u,p**(u+1))==0 for u in range(s))
    mod=p*P
    lead=J(P,mod)
    values=[J(P*h,mod) for h in range(1,6)]
    for h,v in enumerate(values,1):
        assert (v-lead*sum(B[i]*B[h-1-i] for i in range(h)))%mod==0
    print('perturbed scalar',p,s,lead,'five J residues',values)
    return lead


assert any([run(7,1),run(7,2),run(11,1)])

