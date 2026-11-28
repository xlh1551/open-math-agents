"""Construct and independently multiply a ternary right inverse from the public selected minor."""
from pathlib import Path
import fcntl
import json
import subprocess
import sys

work = Path(__file__).resolve().parent
lock = (work/'seven-ternary-inverse.lock').open('a')
fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
for middle in map(int, sys.argv[1:]):
    data = json.loads((work/f'tensor-seven-ternary-{middle}.json').read_text())
    a,b,c,r = (data[key] for key in ('a','b','c','r'))
    n = a*b*c
    width = ((n+63)//64)*8
    base = a+b+c
    cols = data['minorColumns']
    assert len(set(cols)) == n
    locations = {col: j for j,col in enumerate(cols)}
    points = data['points']
    def nonzero(i,j,k):
        for t,(x,y,z) in enumerate(points):
            off = t*base
            for col,value in ((off+i,y[j]*z[k]),(off+a+j,x[i]*z[k]),(off+a+b+k,x[i]*y[j])):
                value %= 3
                if value and col in locations:
                    yield locations[col], value
    minor = work/f'seven-ternary-minor-{middle}.bin'
    inverse = work/f'seven-ternary-inverse-{middle}.bin'
    if not inverse.exists():
        with minor.open('wb') as fp:
            for i in range(a):
                for j in range(b):
                    for k in range(c):
                        plus = minus = 0
                        for pos,value in nonzero(i,j,k):
                            if value==1: plus |= 1<<pos
                            else: minus |= 1<<pos
                        fp.write((plus | minus).to_bytes(width,'little'))
                        fp.write(minus.to_bytes(width,'little'))
        tmp = inverse.with_suffix('.tmp')
        subprocess.run([work/'ternary-right-inverse',str(n),minor,tmp],check=True)
        tmp.replace(inverse)
    rows = []
    with inverse.open('rb') as fp:
        for _ in range(n):
            nz = int.from_bytes(fp.read(width),'little')
            mn = int.from_bytes(fp.read(width),'little')
            assert mn & ~nz == 0
            rows.append((nz^mn,mn))
        assert not fp.read(1) and inverse.stat().st_size == 2*n*width
    # Check A B = I independently. Use radix-4 lanes to sum up to two ternary
    # digits without a carry between lanes, or equivalently the two Boolean planes.
    for i in range(a):
        for j in range(b):
            for k in range(c):
                pos = neg = 0
                for column,value in nonzero(i,j,k):
                    rp,rm = rows[column]
                    if value == 2: rp,rm = rm,rp
                    # Combine via nonzero/sign gating; opposite signs cancel.
                    active = pos|neg
                    incoming = rp|rm
                    equal = (pos&rp)|(neg&rm)
                    out = (active^incoming)|equal
                    neg = (neg&~incoming)|(rm&~active)|(pos&rp)
                    pos = out^neg
                index = (i*b+j)*c+k
                assert (pos,neg)==(1<<index,0), (middle,i,j,k)
    print(f'{n} full exact products A B = I checked independently over F3 (m={middle})', flush=True)
    if minor.exists(): minor.unlink()
