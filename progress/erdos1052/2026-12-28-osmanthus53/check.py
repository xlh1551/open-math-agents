"""Replay group 21 using inclusive bounds on shifted primes and the small table."""
from collections import Counter
from ast import literal_eval
from pathlib import Path
from hashlib import sha256
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-orris53"
if not source.is_dir():
    source = here.parent / "orris53"
src = source / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "c14715ac1be404faa6c4ebaa6f339a0ef13a902c015ce208b4f903054991f131"
prev = run_path(str(src))

tier,windows,child,reduced,rows = (prev[k] for k in ('tier','windows','child','reduced','rows'))
stats = Counter()
def run(depth,L,j,u,v,F):
    stats[depth,'visited']+=1
    short = tier(u,v,j,L)
    if short!='open':
        stats[depth,short]+=1
        return
    opts = list(windows(L,j,u,v))
    assert opts
    lo,top,c = opts[0]
    if top<=lo or not c:
        stats[depth,'empty']+=1
        return
    assert top<=58000 and depth<2
    stats[depth,'scan']+=1
    stats[depth,'largest_shift_bound']=max(stats[depth,'largest_shift_bound'],top)
    for p,i,C in rows:
        if lo<=p<top and i<=c and F.issuperset(C):
            assert (p+1)%(2**(i+1))==2**i and p%6==1
            assert set(C)=={q for q in F if (p+1)%q==0}
            run(depth+1,*child(u,v,j,F,p,i))

def main():
    cases = prev['prev']['cases']
    assert cases[20][:2]==(0,(1,5,3,1,2))
    src = (here/'Osmanthus53Complete.lean').read_text()
    assert 'if b then olxRemaining true' in src
    high = literal_eval(src.split('else ')[1].splitlines()[0])
    assert high == [cases[t-1][1] for t in (12,13,17,19)]
    for state in reduced(21):
        run(0,*state)
    print('depth visited denominator price empty scan largest_shift_bound')
    for d in range(3):
        counts = [stats[d,k] for k in ('visited','den','two','empty','scan','largest_shift_bound')]
        assert counts[0]==sum(counts[1:5])
        print(d,*counts)
    assert [stats[d,'visited'] for d in range(3)]==[418,15,2]
    assert [stats[d,'scan'] for d in range(3)]==[6,1,0]

if __name__=='__main__':
    main()
