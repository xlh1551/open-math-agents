"""Independently construct the border matrix, its inverse, and no-carry certificates."""
import json
from pathlib import Path
import numpy as np
w=Path(__file__).resolve().parent
B=1<<26
def pack(ds):
    v=0
    for d in reversed(ds):v=(v<<26)+int(d)
    return v
for m in [8,9,10,14,15,32,33]:
    src=json.loads((w/f'tensor-eight-border-{m}.json').read_text())
    p=src['p']; assert p==31
    base,extra=src['base'],src['extra']; r=len(base); d=m+2;e=m+3
    rows=[]
    for i in range(8):
        for j in range(d):
            for k in range(e):
                if j>=2 and k>=2:continue
                row=[]
                for x,y,z in extra:
                    row.extend(y[j]*z[k] if h==i else 0 for h in range(8))
                    row.extend(x[i]*z[k] if h==j else 0 for h in range(d))
                    row.extend(x[i]*y[j] if h==k else 0 for h in range(e))
                for x,y,z in base:
                    row.extend(x[i]*z[k-2] if h==j and k>=2 else 0 for h in range(2))
                    row.extend(x[i]*y[j-2] if h==k and j>=2 else 0 for h in range(2))
                rows.append(row)
    A=np.array(rows,dtype=np.int64)
    n,J=A.shape
    assert n==src['rank'] and J==8*(8+d+e)+4*r
    selected=src['minorColumns']
    A0=A[:,selected]%p
    Q=np.concatenate([A0,np.eye(n,dtype=np.int64)],axis=1)
    for k in range(n):
        row=k+int(np.flatnonzero(Q[k:,k])[0])
        Q[[k,row]]=Q[[row,k]]
        Q[k]=Q[k]*pow(int(Q[k,k]),-1,p)%p
        multipliers=Q[:,k].copy();multipliers[k]=0
        Q=(Q-multipliers[:,None]*Q[k])%p
    assert np.array_equal(Q[:,:n],np.eye(n,dtype=np.int64))
    V=np.zeros((J,n),dtype=np.int64)
    V[selected,:]=Q[:,n:]
    product=A@V; identity=np.eye(n,dtype=np.int64)
    assert np.array_equal(product%p,identity)
    quotient=(product-identity)//p
    assert np.min(quotient)>=0 and np.max(quotient)<2**20
    assert np.max(V)<32 and np.max(A.sum(axis=1))*32 < B
    words=[pack(row) for row in V];qw=[pack(row) for row in quotient]
    for j,row in enumerate(rows):
        assert sum(coef*word for coef,word in zip(row,words) if coef)==(1<<(26*j))+31*qw[j]
    (w/f'eight-border-words-{m}.txt').write_text('\n'.join(hex(x) for x in words)+'\n')
    (w/f'eight-border-quotients-{m}.txt').write_text('\n'.join(hex(x) for x in qw)+'\n')
    print(f'Base {m}: {n}x{J}, modular inverse verified; all {n} packed integer identities exact.',flush=True)
