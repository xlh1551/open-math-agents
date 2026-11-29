from pathlib import Path
import json,hashlib,sys
def inverse(rec):
    a,b,c,r = [rec[k] for k in ('a','b','c','r')]
    n=a*b*c
    points=rec['factors']; selected=rec['minorColumns']
    position={col:i for i,col in enumerate(selected)}
    def support(i,j,k):
        for t,(x,y,z) in enumerate(points):
            start=t*(a+b+c)
            xi,yj,zk=(x>>i)&1,(y>>j)&1,(z>>k)&1
            if yj and zk:yield start+i
            if xi and zk:yield start+a+j
            if xi and yj:yield start+a+b+k
    rows=[]
    for i in range(a):
        for j in range(b):
            for k in range(c):
                word=sum(1<<position[u] for u in support(i,j,k) if u in position)
                rows.append(word|(1<<(n+len(rows))))
    for start in range(0,n,8):
        width=min(8,n-start);end=start+width
        bits=[1<<p for p in range(start,end)]
        for j in range(width):
            pivot=start+j
            for rr in range(pivot,n):
                row=rows[rr]
                for t in range(j):
                    if row&bits[t]:row^=rows[start+t]
                rows[rr]=row
                if row&bits[j]:break
            else:raise ValueError('singular minor')
            rows[pivot],rows[rr]=rows[rr],rows[pivot]
            for prev in range(start,pivot):
                if rows[prev]&bits[j]:rows[prev]^=row
        table=[0]
        for row in rows[start:end]:table.extend([v^row for v in table])
        mask=(1<<width)-1
        for rr in range(start):
            row=rows[rr];rows[rr]=row^table[(row>>start)&mask]
        for rr in range(end,n):
            row=rows[rr];rows[rr]=row^table[(row>>start)&mask]
        if start and start%4096==0:print('inverse pivots',start,'of',n,flush=True)
    left=(1<<n)-1
    inv=[0]*(r*(a+b+c))
    for i,col in enumerate(selected):
        assert rows[i]&left==1<<i
        inv[col]=rows[i]>>n
    for i in range(a):
        for j in range(b):
            for k in range(c):
                word=0
                for u in support(i,j,k):word^=inv[u]
                assert word==1<<((i*b+j)*c+k)
    return inv
def paged(key,values):
    out=[]; tier=list(values); power=0
    while len(tier)>16:
        nxt=[]
        for j in range(0,len(tier),16):
            nm=f'{key}T{power}B{j//16}'
            out.append(f'private def {nm} (i : ℕ) : ℕ :=\n  match (i/{16**power})%16 with\n'+''.join(f'  | {k} => {val}\n' for k,val in enumerate(tier[j:j+16]))+'  | _ => 0\n')
            nxt.append(nm+' i')
        tier=nxt;power+=1
    out.append(f'def {key} (i : ℕ) : ℕ :=\n  match i/{16**power} with\n'+''.join(f'  | {k} => {val}\n' for k,val in enumerate(tier))+'  | _ => 0\n')
    return '\n'.join(out)
base=Path(__file__).resolve().parent
rec=json.loads((base/'witness.json').read_text())
def full_index(i):
    if i<4270:return i
    t,j=divmod(i-4270,8)
    return (35+t)*122+9+j
rec=dict(a=9,b=8,c=105,r=455,factors=rec['points']+[(x,0,z) for x,z in rec['external']],
    minorColumns=[full_index(i) for i in rec['minorColumns']])
full=inverse(rec)
words=[full[full_index(i)] for i in range(7630)]
expected=json.loads((base/'pages.json').read_text())
dst=None if sys.argv[1]=='--verify' else Path(sys.argv[1])
if dst:dst.mkdir(parents=True,exist_ok=True)
for i in range(0,len(words),256):
    j=i//256
    name=f'NineBlock104Page{j}.lean'
    src='import TensorPackedLookup\nnamespace TensorNineBlock104\n'+paged(f'page{j}',[hex(x) for x in words[i:i+256]])+'\nend TensorNineBlock104\n'
    assert hashlib.sha256(src.encode()).hexdigest()==expected.pop(name),name
    if dst:(dst/name).write_text(src)
assert not expected
print('Rebuilt and checked every inverse page.')
