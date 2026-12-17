"""Rational interval check of the two entropy supporting lines. Python 3.10+."""
from fractions import Fraction as F
from functools import lru_cache

def pair(a):
    return a if isinstance(a, tuple) else (F(a), F(a))

def add(*xs):
    return tuple(map(sum,zip(*(pair(x) for x in xs))))

def mul(q,a):
    x,y=pair(a)
    return (x*q,y*q) if q>=0 else (y*q,x*q)

def atanh2(x):
    # log x for 1 <= x <= 2
    assert 1<=x<=2
    z=(x-1)/(x+1)
    s=F(0); w=z
    for j in range(22):
        s+=2*w/(2*j+1)
        w*=z*z
    return s,s+2*w/(45*(1-z*z))

@lru_cache(None)
def log(x):
    x=F(x)
    assert x>0
    k=0
    while x<1: x*=2; k-=1
    while x>2: x/=2; k+=1
    a,b=atanh2(x)
    u,v=atanh2(F(2))
    return k+a/v,k+b/u

def J(x,y):
    return add(mul(x,log((x+y)/x)),mul(y,log((x+y)/y)))

def h(x):
    return J(x,1-x)

def Jp(x,y,dx,dy):
    return add(mul(dx,log((x+y)/x)),mul(dy,log((x+y)/y)))

def tangent(v,d,z,lo,hi):
    return v[1]+max(mul(lo-z,d)[1],mul(hi-z,d)[1])

def show(x):
    n=(x*10**10).__ceil__()
    return f'{n//10**10}.{n%10**10:010d}'

a,b,r,R=map(F,('0.285','0.485','0.45','0.464'))
assert 0<a<b<1 and 0<r<1
assert h(a)[1]/2<R
for c,t,x in [(R,F('0.317522'),F('0.428988')),(F('0.5'),F('0.311983'),F('0.386580'))]:
    g=1-b-t
    z=add(J(t,g),mul(-1,J(r*t,g)),mul(1-c,J(r*t,1-t)))
    dz=add(Jp(t,g,1,-1),mul(-1,Jp(r*t,g,r,-1)),mul(1-c,Jp(r*t,1-t,r,-1)))
    B=tangent(z,dz,t,F(0),1-b)
    assert B<R
    A=mul(c-1,h(a)); D=add(B,mul(-1,h(b)))
    slope=mul(1/(b-a),add(D,mul(-1,A)))
    v=add(h(x),A,mul(x-a,slope))
    d=add(log((1-x)/x),slope)
    C=tangent(v,d,x,a,b)
    assert C<R
    print(f'c = {c}, high part <= {show(B)}, mixed part <= {show(C)}')
print('All three density ranges passed. The endpoint upper bounds are strict.')
