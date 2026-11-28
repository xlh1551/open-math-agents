from pathlib import Path
import json,subprocess,sys
w=Path(__file__).resolve().parent
for m in map(int,sys.argv[1:]):
    d=json.loads((w/f'tensor-seven-ternary-{m}.json').read_text())
    a,b,c,r=[d[k] for k in ['a','b','c','r']];n=a*b*c;WIDTH=((n+63)//64)*8
    cols=d['minorColumns'];assert len(set(cols))==n
    mapping={col:i for i,col in enumerate(cols)}
    ph=w/f'seven-ternary-minor-{m}.bin'
    with ph.open('wb') as f:
        for i in range(a):
            for j in range(b):
                for k in range(c):
                    nz=neg=0
                    for t,(x,y,z) in enumerate(d['points']):
                        off=t*(a+b+c)
                        for key,val in [(off+i,y[j]*z[k]),(off+a+j,x[i]*z[k]),(off+a+b+k,x[i]*y[j])]:
                            pos=mapping.get(key)
                            if pos is not None and val%3:
                                nz|=1<<pos
                                if val%3==2:neg|=1<<pos
                    f.write(nz.to_bytes(WIDTH,'little'));f.write(neg.to_bytes(WIDTH,'little'))
    subprocess.run([w/'check-seven-ternary-rows',str(n),ph],check=True)
    ph.unlink()
