"""The three fixed determinants used for the all-prime, all-height transport."""
from math import comb, gcd
from certificate import matrix_levels
from transport_check import det

B = [sum(comb(n,i)**2*comb(n+i,i) for i in range(n+1)) for n in range(15)]
H = [[b*n**j for b in (B[n],B[n-1]) for j in range(5)] for n in range(1,15)]
d1,d2 = det(H[:10]),det(H[1:11])
assert gcd(d1,d2) == 2**22*3**11*5**10*7**3
R = []
for n in [1,2,3,4,5,6,7,14]:
    row = H[n-1]
    R.extend([row+[0]*10,[0]*10+row])
for k in range(1,5):
    R.append([s[k-j] if 0<=k-j<len(s) else 0
              for s in ([0],[-1,-2,-1],[0,0,-1],[3,11,11]) for j in range(5)])
assert det(R)%7 == 5
a,b = matrix_levels(7,1,3)
for f,g in zip(a,b):
    assert all(((f[i] if i<len(f) else 0)-(g[i] if i<len(g) else 0))%343==0
               for i in range(max(len(f),len(g))))
print('integer determinants:',d1,d2,'gcd:',gcd(d1,d2))
print('exceptional determinant modulo 7:',det(R)%7,'initial matrix: PASS')

