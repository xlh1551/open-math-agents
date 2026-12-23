# Two possible upper prefixes

Under the [restricted hypotheses](../boronia/README.md), a failure with upper gap 16 or 18 has \(t=11\) or \(12\), respectively, in [Endive's notation](../endive/EndiveData.lean). Put \(w=e\bmod 4\), \(P_k=\lfloor(2^j-d)/2^{j-h-k}\rfloor\), and \(N=\lfloor(q-1)/2^u\rfloor\).

[**cms_centres**](CamassiaCentres.lean) proves that one of the entries in the corresponding row must hold. A prefix at depth \(k\) includes the condition \(k\le m\).

| \((t,w)\) | \(P_{24}=2^{24}\) | \(P_{56}=31\cdot 2^{52}\) |
|---|---|---|
| \((11,3)\) | \(N=256\) | \(N=961\) |
| \((12,1)\) | \(N=512\) | Impossible |

[CamassiaFilters](CamassiaFilters.lean) checks \(4h+m+t\equiv0\pmod 6\) at the last depth and applies the suffix condition at depth \(t-1\). There the lower prefix equals \(N\), and the residue of \(\lfloor(d-1)/2^u\rfloor\) modulo 15 is that of \(2^t+N-2^w-1\). This removes the otherwise possible lower prefix 1922 in the second row.

[CamassiaSearch](CamassiaSearch.lean) starts at depth 2 with all 15 height residues congruent to 1 modulo 4 and every pair of initial prefixes in the proven ranges. It discards paths when they reach a listed prefix. The kernel checks that no other path can end early or reach depth 115. [CamassiaCentres](CamassiaCentres.lean) connects that computation to any actual witness by induction. The argument places no upper bound on \(m\).

These are necessary conditions. The general height bound and Erdős 1052 remain open.

[Independent integer check](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
