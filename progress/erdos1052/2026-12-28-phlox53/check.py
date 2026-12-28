"""Independent ordered-state and coverage checks for the high-case certificates."""
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from pathlib import Path
from re import findall, fullmatch, MULTILINE
from runpy import run_path

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent

def sibling(folder):
    signed = here.parent / ("2026-12-28-" + folder)
    return signed if signed.is_dir() else here.parent / folder

src = sibling("perilla53") / "check.py"
assert sha256(src.read_bytes()).hexdigest() == "e2e0cfccf788117c984d3241b048a90d8ffaea8da5e94bd1b0d4267cfdcc03bf"
pilot = run_path(str(src))
keys = pilot['keys']
keys.clear()
paths, edges, cuts = {}, {}, {}
def read(folder):
    ids = set()
    for file in sorted(folder.glob("*.lean")):
        if file.name == "KernelReplay.lean":
            continue
        text = file.read_text()
        for number, data in findall(r'def psf13_k(\d+) : PnxKey :=\s*(\([^\n]+\))', text):
            n = int(number)
            f,l,j,u,v,J = literal_eval(data)
            assert n not in keys and J == sorted(set(J), reverse=True)
            keys[n] = (f,l,j,u,v,tuple(J))
        for number,goal,proof in findall(r'theorem psf13_t(\d+) : ([^\n]+) :=\n((?:  [^\n]+\n)+)', text):
            n = int(number)
            assert n not in cuts and n not in edges
            ids.add(n)
            if goal == f'pnxDone false psf13_k{number} = true':
                assert n in keys
            else:
                bits, = findall(r'^pnxPiece false \(ppvVector false\) \(ppvMasks false\) \[([a-z,]*)\] = true$', goal)
                assert n not in keys
                paths[n] = tuple(reversed(bits.split(','))) if bits else ()
                assert set(paths[n]) <= {'true','false'}
            joined = fullmatch(r'\s*pnx_join psf13_t(\d+) psf13_t(\d+)\s*', proof)
            if joined:
                edges[n] = tuple(map(int, joined.groups()))
            else:
                cuts[n] = list(map(int, findall(r'pnx_cons psf13_t(\d+)', proof)))
        assert len(findall(r'^theorem psf13_t\d+ : ', text, flags=MULTILINE)) == len(
            findall(r'theorem psf13_t(\d+) : ([^\n]+) :=\n((?:  [^\n]+\n)+)', text))
    return ids

def prefix(bits):
    pilot['path'][:] = bits
    return pilot['prefix']()

def check(ids):
    assert set(cuts) | set(edges) == set(keys) | set(paths)
    total = Counter()
    for n in sorted(ids):
        if n in edges:
            a,b = edges[n]
            assert a < n and b < n
            assert paths[a] == paths[n]+('false',)
            assert paths[b] == paths[n]+('true',)
            total['joins'] += 1
            continue
        assert all(i < n and i in keys for i in cuts[n])
        roots = [keys[n]] if n in keys else prefix(paths[n])
        total['keys' if n in keys else 'paths'] += 1
        total['references'] += len(cuts[n])
        total['roots'] += len(roots)
        total += pilot['walk'](roots, cuts[n])
    fields = 'keys paths joins references roots states scans full fast'.split()
    print(*fields)
    print(*(total[k] for k in fields))
    return total

if __name__ == "__main__":
    ids = read(here)
    sides = {2751,2753,2755,2757,2759,3022,3024,4005,4007,4010,4012,*range(4015,4026,2)}
    assert ids == set(range(39)) | sides
    stats = check(ids)
    frontier = {paths[n] for n in sides}
    assert len(frontier) == len(sides)
    todo = ['111111101011', '111111011110', '111111011010']
    masks = pilot['prev']['cases'][12][2]
    allowed, entries = set(), []
    for p,c,C in pilot['rows']:
        if p < pilot['L'] and any(p not in A for A in masks) and allowed.issuperset(C):
            entries.append((p,C))
            allowed.add(p)
    chosen = []
    for digits in todo:
        bits = tuple('true' if d=='1' else 'false' for d in digits)
        assert bits not in frontier
        frontier.add(bits)
        used, free = set(), set()
        for (p,C),take in zip(entries[:12],bits,strict=True):
            if take == 'true':
                assert set(C) <= free
                free.difference_update(C)
                free.add(p)
                used.add(p)
        live = sum(used.isdisjoint(A) for A in masks)
        assert live
        chosen.append(used)
        print(digits, len(prefix(bits)), "roots", live, "masks", sorted(used))
    final = (here/'Phlox53Complete.lean').read_text()
    for tag,digits,used in zip("ABC",todo,chosen,strict=True):
        bits, = findall(r'def phx'+tag+r' := \[([a-z,]+)\]',final)
        assert bits.split(',') == ['true' if b=='1' else 'false' for b in reversed(digits)]
        members, = findall(r'def phxSet'+tag+r' : Finset ℕ := \{([0-9,]+)\}',final)
        assert list(map(int,members.split(','))) == sorted(used)
    always = set.intersection(*chosen)
    assert always == {37,43,73,241,373,577,967,1153}
    assert [s-always for s in chosen] == [{607,1213},{631,1087},{631}]
    while frontier != {()}:
        leaf = max(frontier, key=len)
        parent = leaf[:-1]
        assert leaf and parent not in frontier
        frontier.remove(parent+('true',))
        frontier.remove(parent+('false',))
        frontier.add(parent)
    assert not any(prefix(paths[n]) for n in sides)
    assert paths[38][:12] == tuple('true' if d=='1' else 'false' for d in todo[0])
    whole = pilot['walk'](prefix(paths[38]), [])
    assert all(stats[k] == whole[k] for k in ('states','scans','full','fast'))
    print("17 closed side branches and 3 remaining paths partition the root")
