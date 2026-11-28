"""Compare the square-root count with literal enumeration and an independent next-jump formula."""
from math import isqrt

def ceildiv(x,y): return -(-x//y)
def rank(n,m): return ceildiv(n*m*(m+1),2*m+n-1)
def closed(n,m):
    a=n-3; e=n*(n-1)*a; k=ceildiv(max(0,isqrt(e+3)+1-(2*m+a+4)),4)
    at=m+2*k
    line=ceildiv(n*(2*at-a)+(e!=0),4)
    return k+rank(n,at)-line
def skip(n,m):
    a=n-3; e=n*(n-1)*a; count=0
    while True:
        slack=4*rank(n,m)-n*(2*m-a)-4
        if slack<=0:return count
        t=ceildiv(max(0,ceildiv(e,slack)-(2*m+n-1)),4)
        assert t>0
        m+=2*t
        assert rank(n,m)<rank(n,m-2)+n
        count+=1
def brute(n,m):
    e=n*(n-1)*(n-3);count=0
    while 2*m+n-1<e:
        count+=rank(n,m+2)<rank(n,m)+n
        m+=2
    return count
for n in [*range(4,65),100,250,1000]:
    vals=[]
    for first in (n,n+1):
        c=closed(n,first)
        assert c==skip(n,first)
        if n<=64: assert c==brute(n,first)
        vals.append(c)
    if n in (7,8,9,16,17,32,64,100,250,1000): print(n,*vals,2+sum(vals))
