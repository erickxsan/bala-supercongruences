"""Direct positive row at both origins and polynomial period at zero deformation."""
from fractions import Fraction as Q
from local import Barray,residue,unit,vp

def check(p):
    n=p**4
    # Use the exact integer recurrence and retain only the precision required.
    mod=p**12
    B=[1,3];a,b=1,3
    for i in range(1,n):
        a,b=b,((11*i*(i+1)+3)*b+i*i*a)//(i+1)**2
        B.append(b%mod)
    def c(i):return ((B[i]+2*B[i-1])*pow(5,-1,mod))%mod
    def H(i):return Q(c(p*i)-c(i),(p*i)**2)
    H2=sum(Q(1,j*j) for j in range(1,p))
    def R(i):return (H(i)-H2*i*B[i-1]/2)/p**3
    D=sum((-1)**j*B[j]**2 for j in range(p))%p
    def shifts(t,axis):
        x,y=(1,0) if axis==0 else (0,1)
        out=[]
        for i in range(1,p):
            k=p*t+i
            x,y=((11*k*(k-1)+3)*x+(k-1)**2*y)*pow(k,-2,p**4)%p**4,x
            out.append((x+2*y)*pow(5,-1,p**4)%p**4)
        return out
    def G(t,i,j):
        v=sum(a*b*pow(p*t+k,-2,p**4) for k,(a,b) in
              enumerate(zip(shifts(t,i),shifts(-1-t,j)[::-1]),1))
        z=v+(residue(H2/10,p**4) if i==j==0 else 0)
        assert z%p**3==0 # R4-R7, including k,l separately
        return z//p**3%p
    def v(j):return [B[j],B[j-1] if j else 0]
    S=sum(v(j)[i]*G(j,i,k)*v(p-1-j)[k] for j in range(p) for i in range(2) for k in range(2))%p
    T=2*sum(residue(R(j),p)*c(p-j) for j in range(1,p))%p
    M=p**3
    E=lambda m:sum(B[i]*B[m-1-i] for i in range(m))
    mod4=p**4
    unit_sum=sum(c(i)*c(n-i)*pow(i,-2,mod4) for i in range(1,n) if i%p)
    assert (unit_sum+residue(H2/10,mod4)*E(M)-p**3*E(M//p)*S)%mod4==0
    residual=sum(residue(R(j),p)*c(M-j) for j in range(1,M))
    assert (2*residual-E(M//p)*T)%p==0
    assert D**2*(S+T)%p==0
    # Period of M(z+p-1)...M(z), as polynomials mod z^7.
    def times(a,b):
        return [sum(a[k]*b[i-k] for k in range(i+1))%p for i in range(7)]
    def poly(*a):return list(a)+[0]*(7-len(a))
    cur=[[poly(1),poly(0)],[poly(0),poly(1)]]
    den=poly(1)
    for j in range(p):
        d=poly((j+1)**2,2*(j+1),1)
        A=[[poly(11*j*(j+1)+3,11*(2*j+1),11),poly(j*j,2*j,1)],[d,poly(0)]]
        cur=[[[sum(t)%p for t in zip(times(A[i][0],cur[0][k]),times(A[i][1],cur[1][k]))]
              for k in range(2)] for i in range(2)]
        den=times(den,d)
    assert den==[0,0,1,0,0,0,0] # (z^p-z)^2
    assert all(all(entry[i]==0 for i in (0,1,3,4,6)) for slot in cur for entry in slot)
    print("K, undeformed period, R11 split",p,(S,T,D))
if __name__=="__main__":
    for p in (7,11,13,17):check(p)
