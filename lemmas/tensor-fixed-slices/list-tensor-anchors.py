"""List every required starting size for fixed n by jumping directly between count drops."""
from argparse import ArgumentParser

def ceiling(x, d):
    return (x+d-1)//d

def count(n, m):
    return ceiling(n*m*(m+1), 2*m+n-1)

def starts(n):
    if n<3:raise ValueError('the fixed-slice theorem assumes n ≥ 3')
    remainder=n*(n-1)*(n-3)
    answer=[]
    for first in (n,n+1):
        m=first
        while True:
            q=count(n,m)
            answer.append((m,q))
            slack=4*q-n*(2*m+3-n)-4
            if slack<=0:break
            denom=2*m+n-1
            offset=ceiling(max(0,ceiling(remainder,slack)-denom),4)
            assert offset>0
            nxt=m+2*offset
            assert count(n,nxt)<count(n,nxt-2)+n and count(n,nxt-2)==q+n*(offset-1)
            m=nxt
    return sorted(answer)

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('slices',type=int,nargs='+')
    parser.add_argument('--summary',action='store_true')
    parser.add_argument('--check',action='store_true',help='compare with every size through the proven cutoff')
    args=parser.parse_args()
    for n in args.slices:
        result=starts(n)
        if args.check:
            cutoff=max(n,ceiling(n*(n-1)*(n-3)-(n-1),2))
            brute=[(m,count(n,m)) for m in range(n,cutoff+2)
                   if m<n+2 or count(n,m)<count(n,m-2)+n]
            assert brute==result
        if args.summary:print(f'{n} slices: {len(result)} starting sizes, last at {result[-1][0]}')
        else:print(n,result)
