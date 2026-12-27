"""Recalculate cost-four pairs directly from unordered prime quadruples."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Independent of the Lean enumeration by five multiplicities.
factors = {11: (F(171,176), F(174,176)), 17: (F(267,272), F(270,272)),
           19: (F(291,304), F(150,152)), 41: (F(162,164), F(162,164)),
           53: (F(210,212), F(210,212)), 79: (F(1251,1264), F(630,632))}


def lower_bound(row, seven, thirty_one):
    value = F(507,512)*F(3071,3072)
    if not seven:
        value *= F(51,64)
    if not thirty_one:
        value *= F(243,256)
    for i, p in enumerate(row):
        value *= factors[p][int(p in row[:i])]
    return value


def tables(text):
    out = {}
    parts = re.findall(r"\| (41|53), (true|false), (true|false) => \[([^\]]*)\]", text)
    for t, a, b, body in parts:
        key = int(t), a == 'true', b == 'true'
        assert key not in out
        pairs = re.findall(r"\((\d+), (\d+)\)", body)
        assert body.replace(' ', '').replace('\n', '') == ','.join(
            f"({M},{m})" for M, m in pairs)
        out[key] = [(int(M),int(m)) for M,m in pairs]
    assert len(out) == 8
    return out


def compare(text):
    lists = tables(text)
    assert 3*79**4 < 2*2**26
    for t in (41,53):
        support = (11,17,19,t,79)
        all_rows = list(combinations_with_replacement(support,4))
        assert len(all_rows) == len(set(map(prod,all_rows))) == 70
        for a,b in product((False,True),repeat=2):
            pairs = []
            for row in all_rows:
                M = prod(row)
                m = M.bit_length()
                assert M < 2**m < 2*M
                price = F(3*M,2*2**m)
                if price <= 1:
                    continue
                assert m <= 25
                if price * lower_bound(row,a,b) <= 1 + F(1,2**17):
                    pairs.append((M,m))
            assert sorted(pairs) == lists[t,a,b]
            print(t, "flags", int(a), int(b), "from", len(all_rows),
                  "quadruples:", len(pairs), "pairs, m up to", max(m for M,m in pairs))
        for a,b in ((False,True),(True,False)):
            assert set(lists[t,True,True]) <= set(lists[t,a,b]) <= set(lists[t,False,False])
    print("Pair count across all flag choices:", sum(map(len,lists.values())))


if __name__ == "__main__":
    compare(Path(__file__).with_name("ChervilTable.lean").read_text())
