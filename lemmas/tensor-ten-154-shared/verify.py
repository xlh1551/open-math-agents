"""Compute the row rank from the point coordinates, independently of the column search."""
from pathlib import Path
import json,sys
w=Path(__file__).resolve().parent
def row_check(x,z,start,block):
    a,c,r=10,154,753
    h,t,ys,y=(block[key] for key in ('h','t','ys','mixed_y'))
    # Put shared x,z variations below the block-specific parameter columns.
    # The variation of the shared middle vector is local, one coordinate per block.
    s=a+c-2
    X=[sum((v>>i&1)<<p for p,v in enumerate(x)) for i in range(a)]
    Z=[sum((v>>k&1)<<p for p,v in enumerate(z)) for k in range(c)]
    Y=[sum((v>>j&1)<<p for p,v in enumerate(ys)) for j in range(h)]
    mask=(1<<t)-1
    LX=[v>>start&mask for v in X];LZ=[v>>start&mask for v in Z]
    A=r*h;C=A+a*t; pivots=[0]*(s+C+c*t); carry=[]
    for i in range(a):
        for j in range(h):
            for k in range(c):
                v=((X[i]&Z[k])<<(j*r))|((Y[j]&LZ[k])<<(A+i*t))|((LX[i]&Y[j])<<(C+k*t))
                v <<= s
                if (y>>j)&1:
                    if k==0 and i>0:v|=1<<(i-1)
                    if i==0 and k>0:v|=1<<(a-1+k-1)
                while v.bit_length()>s:
                    p=v.bit_length()-1
                    if pivots[p]:v^=pivots[p]
                    else:pivots[p]=v;break
                else:carry.append(v)
    rank=sum(bool(v) for v in pivots)
    assert rank+len(carry)==a*h*c
    return rank,carry
def run(f):
    z=json.loads(f.read_text())
    assert len(z['x'])==len(z['z'])==753 and z['x'][-1]==z['z'][-1]==1
    assert all(0<v<2**10 for v in z['x']) and all(0<v<2**154 for v in z['z'])
    assert [(b['h'],b['t']) for b in z['blocks']]==[(8,38)]+[(7,34)]*21
    assert all(len(b['ys'])==b['t'] and all(0<y<2**b['h'] for y in b['ys']+[b['mixed_y']]) for b in z['blocks'])
    loc=0;start=0;m=[0]*162;totrows=0;rs=[]
    for j,block in enumerate(z['blocks']):
        n,cs=row_check(z['x'],z['z'],start,block)
        h,t=block['h'],block['t'];start+=t
        assert len(cs)==(140 if j==0 else 1)
        for v in cs:
            while v:
                p=v.bit_length()-1
                if m[p]:v^=m[p]
                else:m[p]=v;break
            else:raise ArithmeticError('dependent global row')
        loc+=n;totrows+=10*h*154; rs.append([n,cs])
        print('independent row check',j+1,'local pivots',n,'new shared directions',len(cs),flush=True)
    assert start==752 and loc+sum(map(bool,m))==totrows==238700
    print('Block-specific rank',loc,'shared rank',sum(map(bool,m)),'total',totrows)
if __name__=='__main__':
    run(Path(sys.argv[1]) if len(sys.argv)>1 else w/'points.json')
