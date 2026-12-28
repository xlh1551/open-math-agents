"""Transform a screen into conservative projected or inclusion-minimal rows. Use 0 for all unprojected rows."""
import json,sys,gzip
from pathlib import Path
if not __debug__:raise RuntimeError("Enable assertions")
path=Path(sys.argv[1])
data=json.loads(gzip.decompress(path.read_bytes()) if path.suffix=='.gz' else path.read_bytes())
cut=int(sys.argv[2]) if len(sys.argv)>2 else 1000000000
for low,rows in zip((1,0),data,strict=True):
    pool=[(tuple(h),frozenset(G+[q for q in E if not cut or q<cut])) for h,G,E in rows]
    selected=[]
    for h,x in sorted(set(pool),key=lambda a:(len(a[1]),a[0],sorted(a[1]))):
        if any(h==a and y<=x for a,y in selected):continue
        selected.append((h,x))
    for h,x in pool:assert any(h==a and y<=x for a,y in selected)
    if cut==0: selected=[(tuple(h),frozenset(G+E)) for h,G,E in rows]
    for h,x in sorted(selected,key=lambda a:(a[0],sorted(a[1]))):
        print(low,*h,len(x),*sorted(x))
