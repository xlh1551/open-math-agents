"""Build packed right inverses over F2 and verify each unselected-column product."""
from pathlib import Path
import json

def inverse(rec):
    a,b,c,r=[rec[k] for k in ('a','b','c','r')]
    points=rec['factors']
    chosen=rec['minorColumns']
    row_count=a*b*c
    pos={j:i for i,j in enumerate(chosen)}
    def support(i,j,k):
        for t,(x,y,z) in enumerate(points):
            offset=t*(a+b+c)
            xi,yj,zk=(x>>i)&1,(y>>j)&1,(z>>k)&1
            if yj and zk: yield offset+i
            if xi and zk: yield offset+a+j
            if xi and yj: yield offset+a+b+k
    rows=[]
    for i in range(a):
        for j in range(b):
            for k in range(c):
                word=sum(1<<pos[u] for u in support(i,j,k) if u in pos)
                rows.append(word|(1<<(row_count+len(rows))))
    for pivot in range(row_count):
        mask=1<<pivot
        swap=next(r for r in range(pivot,row_count) if rows[r]&mask)
        rows[pivot],rows[swap]=rows[swap],rows[pivot]
        source=rows[pivot]
        for q,line in enumerate(rows):
            if q!=pivot and line&mask:
                rows[q]=line^source
    inverse_rows=[0]*(r*(a+b+c))
    for i,column in enumerate(chosen):
        assert rows[i]% (1<<row_count) == 1<<i
        inverse_rows[column]=rows[i]>>row_count
    for i in range(a):
        for j in range(b):
            for k in range(c):
                out=0
                for u in support(i,j,k):out ^= inverse_rows[u]
                assert out == 1<<((i*b+j)*c+k)
    return inverse_rows
if __name__=='__main__':
    import sys
    for fn in sys.argv[1:]:
        p=Path(fn)
        data=json.loads(p.read_text())
        rows=inverse(data)
        p.with_name('tensor-right-inverse-'+str(data['b'])+'.txt').write_text('\n'.join(hex(v) for v in rows)+'\n')
        print('Verified full rectangular right inverse for', data['a'],data['b'],data['c'],flush=True)
