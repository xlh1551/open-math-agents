"""Count the avoided terms of the three pilot subtrees and check each child bound directly."""
from collections import Counter
from math import factorial, gcd
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("enable assertions")

from hashlib import sha256
here = Path(__file__).resolve().parent
source = here.parent / "2026-12-28-phlox53" / "check.py"
if not source.exists():
    source = here.parent / "phlox53" / "check.py"
assert sha256(source.read_bytes()).hexdigest() == "72bfd092bb079bfee640253697a54da0aa089d8b092cc34724b3ed79739d1a12"
ph = run_path(str(source))
ore = ph['pilot']['ore']
ol = ore["prev"]
S, D = ol["S"], ol["D"]
levels = dict(ol["levels"])
small = factorial(100)
seeds, summary = Counter(), Counter()


def rad13(w):
    return 1 << min(120, max(0, 377-max(1, (w-1).bit_length())))


def verify_tier(w, z, x):
    R = rad13(w)
    assert x <= R and 13 <= R
    assert w*R <= 1 << 377
    assert (x+1)*R*z*(D+1) < (x+1)*(R-13)*w*D


def run(L, j, u, v, F):
    summary["states"] += 1
    if ol["tier"](u,v,j,L) != "open":
        return
    lo, top, c = next(ore["windows"](L,j,u,v))
    if top <= lo or not c:
        return
    summary["scans"] += 1
    allowed = sorted(F.union(S))
    assert all(q >= 2 and (q <= 53 or q % 3 == 1) for q in allowed)
    R = rad13(u*top)
    skip = (j-c == 13 and top <= R and
            v*(D+1)*R*(lo+1) < u*D*max(0,R-13)*lo)
    seeds[c, skip] += 1
    if skip:
        summary["roots dropped"] += 1

    def generate(i, n, start):
        for a in range(start, len(allowed)):
            q = allowed[a]
            x = n*q
            if x > top or (q > 53 and n%3 != 2):
                break
            summary["products"] += 1
            omit = skip and i == c
            if omit:
                summary["products dropped"] += 1
            if x > lo and x%6 == 2:
                p = x-1
                if omit:
                    g = gcd(u*p,v*x)
                    verify_tier(u*p//g,v*x//g,x)
                    summary["gcd checks dropped"] += 1
                if gcd(p,small) == 1:
                    if omit:
                        summary["Fermat checks dropped"] += 1
                    if pow(2,p-1,p) == 1:
                        nxt = ore["child"](u,v,j,F,p,i)
                        summary["children"] += 1
                        if omit:
                            assert nxt[1] == 13
                            verify_tier(nxt[2],nxt[3],nxt[0])
                            summary["children dropped"] += 1
                        run(*nxt)
            if x*q <= top:
                generate(i, x, a + (q not in S))

    for i in range(1,c+1):
        generate(i,1<<i,0)


ids = ph['read'](here)
assert ids == set(range(3026,3057))
assert ph['cuts'][3056] == list(range(3052,3056))
refs = [j for pair in ph['edges'].values() for j in pair]
refs += [j for group in ph['cuts'].values() for j in group]
assert sorted(refs) == sorted(ids-{3036,3051,3056})
stats = ph['check'](ids)
for n in (3036,3051,3056):
    roots = [ph['keys'][n]] if n==3056 else ph['prefix'](ph['paths'][n])
    for f,L,j,u,v,J in roots:
        run(L,j,u,v,frozenset(J))
assert summary['states'] == stats['states'] and summary['scans'] == stats['scans']
assert 0 < summary['roots dropped'] <= summary['scans']
assert 0 < summary['products dropped'] <= summary['products']
print("cost roots_dropped roots_retained")
for c in sorted({c for c, flag in seeds}):
    print(c, seeds[c,True], seeds[c,False])
for category,total in sorted(summary.items()):
    print(category,total)

