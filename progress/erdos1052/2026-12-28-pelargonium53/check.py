"""Check the first two prefix subtrees and one instance of full-key reuse."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from pathlib import Path
from re import findall
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-passiflora53"
if not source.is_dir():
    source = here.parent / "passiflora53"
src = source / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "316f5960db159ec1c2c7e2149f5d35ae47d5018812a2504d6eb1e6d51b2e0df0"
pilot = run_path(str(src))
run = pilot['run']

def check_keys():
    text = (here/'Pelargonium53Keys.lean').read_text()
    keys = {}
    for n,data in findall(r'def psf08_k(\d+) : PnxKey :=\s*(\([^\n]+\))',text):
        f,l,j,u,v,J = literal_eval(data)
        assert J==sorted(set(J),reverse=True)
        keys[int(n)]=(f,l,j,u,v,tuple(J))
    assert sorted(keys)==[31,32]
    full = run([keys[32]])
    short = run([keys[32]],keys[31])
    child = run([keys[31]])
    assert short.pop('hit')==1 and short+child==full
    print('key states products saved_states saved_products')
    print(32,full['states'],full['products'],child['states'],child['products'])

def check_paths():
    text = (here/'Pelargonium53Complete.lean').read_text()
    names = findall(r'theorem psf08_t(\d+) : pnxPiece true \(ppvVector true\) \(ppvMasks true\) \[([a-z,]+)\] = true :=\n  ([^\n]+)',text)
    paths = {}
    children = {}
    for n,bits,proof in names:
        n=int(n)
        path=tuple(reversed(bits.split(',')))
        assert set(path)<={'true','false'} and n not in paths
        paths[n]=path
        if proof.startswith('pnx_join'):
            a,b=map(int,findall(r'psf08_t(\d+)',proof))
            assert paths[a]==path+('false',) and paths[b]==path+('true',)
            children[n]=(a,b)
    assert sorted(paths)==list(range(30)) and len(children)==14
    assert sorted(j for pair in children.values() for j in pair)==[i for i in range(30) if i not in (8,29)]
    assert paths[8][:len(paths[29])]!=paths[29] and paths[29][:len(paths[8])]!=paths[8]

    # Enumerate each path independently from the original prefix rows.
    # Check equality of multisets so repeated states retain multiplicity.
    def leaves(n):
        pilot['path'][:]=paths[n]
        return Counter(pilot['prefix']())
    sets={n:leaves(n) for n in paths}
    for n,(a,b) in children.items():
        assert sets[n]==sets[a]+sets[b]
    print('task choices leaves states products')
    for n in (8,29):
        roots=list(sets[n].elements())
        stats=run(roots)
        print(n,len(paths[n]),len(roots),stats['states'],stats['products'])

if __name__=='__main__':
    check_keys()
    check_paths()
