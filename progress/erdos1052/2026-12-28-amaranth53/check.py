"""Audit Amaranth53 with independent direct product enumeration.

Run with Python 3 -B and an ember-next argument, or place this script in
the Amaranth53 release alongside the dated predecessor packages.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

HERE = Path(__file__).resolve().parent
ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else HERE.parent
GROUPS = {"Plain": 4, "Major": 8, "Minor": 3}
BUSY = {
    (78295126882229324171621603961650333799562088087141940861319477, 22),
    (67997805902350664923676355711700566224744465618096490167962597, 22),
    (2378914408226694799693763792056183264049041875160298607714553962469, 21),
}
SPECIAL = 2166721


def package(name):
    for candidate in (ROOT / name, ROOT / ("2026-12-28-" + name)):
        if candidate.is_dir():
            return candidate
    raise FileNotFoundError(name)


def pinned(path, digest):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == digest, path
    return data


def audit_sources(directory):
    expected = {(kind, i) for kind, size in GROUPS.items() for i in range(size)}
    pattern = (
        r"theorem amr(Plain|Major|Minor)([0-9]+) : aly\1 "
        r"aln35Base aln44Base aln35Table aln44Table \2 = true := by\n  decide \+kernel\n"
    )
    found = set()
    for path in sorted(directory.glob("Amaranth53*.lean")):
        for kind, i in re.findall(pattern, path.read_text()):
            assert path.stem == f"Amaranth53{kind}{i}"
            found.add((kind, int(i)))
    assert found == expected
    assert len(list(directory.glob("Amaranth53*.lean"))) == 17
    print("Source audit: 15 exact decision statements and 17 modules")


def audit_manifest():
    source = ROOT / "eyr" / "after-alyssum53"
    digest = "6ffa66a3a478c1fe5bd7b112466c9e61db8011d421d3e53c37c633f71b77d414"
    if (source / "pieces.py").is_file():
        generator = source / "pieces.py"
        pinned(generator, "f10d1e496f60821b65161784472ab82b4c1796fcccc7edff2e67d65437de31e7")
        with TemporaryDirectory(prefix="amaranth53-") as temp:
            directory = Path(temp)
            manifest = check_output([sys.executable, "-B", str(generator)], cwd=directory)
            assert manifest == pinned(source / "pieces.sha256", digest)
            for line in manifest.decode().splitlines():
                checksum, name = line.split()
                pinned(directory / name, checksum)
            audit_sources(directory)
    else:
        match = next(
            (directory for directory in (HERE, *sorted(ROOT.glob("*-amaranth53")))
             if (directory / "Amaranth53Complete.lean").is_file()),
            HERE,
        )
        audit_sources(match)
        order = [("Plain", 3), ("Major", 3), ("Major", 6), ("Minor", 1)]
        order += [(kind, i) for kind, size in GROUPS.items() for i in range(size)
                  if (kind, i) not in order]
        stems = [f"Amaranth53{kind}{i}" for kind, i in order]
        stems += ["Amaranth53Checks", "Amaranth53Complete"]
        manifest = "".join(f"{sha256((match / (stem + '.lean')).read_bytes()).hexdigest()}"
                           f"  {stem}.lean\n" for stem in stems)
        assert sha256(manifest.encode()).hexdigest() == digest
    print("Manifest: all 17 source hashes verified")


def instrument(source):
    code, marker, _ = source.partition("\nvisit(0,budget-K,")
    assert marker
    edits = {
        "cross_check = True": "cross_check = False",
        "        search(free,r,h,j,K,a,x)": "        initial.append((free,r,h,j,K,a,x))",
        "            stats['in interval']+=1": (
            "            if not permit(5-len(path),p): continue\n"
            "            edge=(origin,path+(p,))\n"
            "            assert edge not in admitted\n"
            "            admitted.add(edge)\n"
            "            stats['in interval']+=1"
        ),
        "            nf={q for q in free": (
            "            assert edge not in survived\n"
            "            survived.add(edge)\n"
            "            nf={q for q in free"
        ),
    }
    for before, after in edits.items():
        assert code.count(before) == 1, before
        code = code.replace(before, after)
    return code


def main():
    audit_manifest()
    alyssum = package("alyssum53")
    pinned(alyssum / "Alyssum53Complete.lean",
           "3b19edb3914ee1daf4fffba6c847781bbf71c38954a394238abb2d9ee70b0b46")
    pinned(alyssum / "Alyssum53Route.lean",
           "272adfa3adadb15648d0e4a52484562dd857c248fd9a537d4fb683fa2c2060f4")
    alnus = package("alnus53") / "check.py"
    pinned(alnus, "b767661ca2fe86ec37ea9c0f2ac037f4e4cd921876f7052101d17d102ae98f9a")
    print(check_output([sys.executable, "-B", str(alnus)], text=True), end="")

    alisma = package("alisma53") / "check.py"
    data = pinned(alisma, "7e52285aeea9629b4ef7a0224908f6a7bb2be452d2ac062e110f5ad8943f5a02")
    initial = []
    env = {"__file__": str(alisma), "initial": initial}
    sys.argv = [str(alisma), str(ROOT)]
    exec(compile(instrument(data.decode()), str(alisma), "exec"), env)
    exec("visit(0,budget-K,ratio(mandatory)/target,set(mandatory),())", env)
    assert tuple(env["stats"][k] for k in ("visits", "leaves", "sizes")) == (16577, 575, 1375)
    assert len(initial) == len({(args[6], args[2]) for args in initial}) == 1375
    assert BUSY <= {(args[6], args[2]) for args in initial}
    print("Catalogue: 16577 visits, 575 selections, 1375 size trials")

    def run(name, gate, permit):
        admitted, survived = set(), set()
        env.update(stats=Counter(), depths=Counter(), permit=permit,
                   admitted=admitted, survived=survived)
        for args in initial:
            x, h = args[6], args[2]
            if gate(x, h):
                env["origin"] = (x, h)
                env["search"](*args)
        print(name, len(admitted), len(survived))
        return admitted, survived

    ungated = lambda x, h: True
    unrestricted = lambda depth, p: True
    busy = lambda x, h: (x, h) in BUSY
    print("Search, in-range trial paths, surviving paths")
    admitted, survived = run("Packed ungated", ungated, unrestricted)
    assert len(admitted) == 43339
    assert env["depths"] == {0: 398, 1: 578, 2: 2921, 3: 434, 4: 34, 5: 2}
    admitted_counts, survived_counts = Counter(), Counter()
    for kind, size in GROUPS.items():
        for i in range(size):
            if kind == "Plain":
                gate = lambda x, h: not busy(x, h) and x // 807 % 4 == i
                permit = unrestricted
            elif kind == "Major":
                gate = busy
                permit = lambda d, p: d != 5 or (p != SPECIAL and p // 2225 % 8 == i)
            else:
                gate = busy
                permit = lambda d, p: (d != 5 or p == SPECIAL) and (d != 4 or p // 1243 % 3 == i)
            trials, survivors = run(f"{kind}{i}", gate, permit)
            admitted_counts.update(trials)
            survived_counts.update(survivors)

    overlap = {edge for edge, count in admitted_counts.items() if count == 3}
    assert len(overlap) == 1
    assert all(origin in BUSY and path == (SPECIAL,) for origin, path in overlap)
    assert dict(admitted_counts) == {edge: 3 if edge in overlap else 1 for edge in admitted}
    assert dict(survived_counts) == {edge: 3 if edge in overlap else 1 for edge in survived}

    # Enumerate every odd product, without the packed tables or modular lookup.
    def direct(free, top, lo, j, h, k, i, a, x):
        products = env["products"](free, top // 2**i)
        env["stats"]["direct"] += len(products)
        return products

    env["shifts"] = direct
    _, direct_survived = run("Direct ungated", ungated, unrestricted)
    assert env["stats"]["direct"] == 5707070
    assert direct_survived == survived
    print(f"All 15 gates cover the packed search, with one shared first step.")
    print(f"Direct enumeration agrees on all {len(survived)} paths surviving the arithmetic tests.")


if __name__ == "__main__":
    main()
