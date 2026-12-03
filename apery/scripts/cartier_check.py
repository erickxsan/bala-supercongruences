"""Independent finite-state check for the constant-term representation at mod 7."""
from math import comb


def multiply(a,b,m):
    out = {}
    for (i,j,k),z in a.items():
        for (u,v,w),c in b.items():
            t = (i+u,j+v,k+w)
            out[t] = (out.get(t,0)+z*c) % m
    return {k:v for k,v in out.items() if v}


one = {(0,0,0):1}
D = multiply({(0,0,0):1,(0,1,0):1},{(0,0,0):1,(0,0,1):1},49)
D = multiply(D,{(1,0,0):-1,(1,-1,-1):-1,(1,-1,0):-1},49)
D.update(one)
p = 7
factor = one
for _ in range(6):
    factor = multiply(factor,D,p)
states = [one]
index = {tuple(one.items()):0}
edges = []
for state in states:
    product = multiply(state,factor,p)
    row = []
    for d in range(p):
        u = {(i//p,j//p,k//p):v for (i,j,k),v in product.items()
             if i%p==d and j%p==0 and k%p==0}
        key = tuple(sorted(u.items()))
        if key not in index:
            index[key] = len(states)
            states.append(u)
        row.append(index[key])
    edges.append(row)

for n in range(200):
    t,u = n,0
    while t:
        u = edges[u][t%p]
        t //= p
    assert states[u].get((0,0,0),0)==sum(comb(n,k)**2*comb(n+k,k) for k in range(n+1))%p
print('Apéry modulo 7:', len(states), 'reachable states;', '200 binomial comparisons')

