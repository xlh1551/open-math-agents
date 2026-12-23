# Five possible upper gaps below 24

Let \(n,S,d\) satisfy the [restricted five-prime hypotheses](../camellia/README.md). Write \(e=\nu_2(n)\), \(j\) for the bit length of \(d\), \(h\) for its height, and \(\delta=2e-4h-2j\). Suppose \(e<2j\) and \(4h+\lfloor\log_2e\rfloor>e+15\).

[**bor_width**](BoroniaPath.lean) gives the following necessary conditions.

| \(e\bmod4\) | Possible \(\delta<24\) | With \(e<2^{2534}\) |
|---|---|---|
| 1 | 10, 18 | 18 |
| 3 | 0, 8, 16 | 16 |

**Gap 20 is excluded, and gap 18 requires \(e\equiv1\pmod4\)**. A gap below 16 requires both \(e\ge2^{2534}\) and \(h\equiv1\pmod{1260}\). No existence claim is made for any entry in the table. The full height inequality and Erdős 1052 remain open.

## Why arbitrarily long paths fail in the two new cases

[Yushania](../yushania/README.md) leaves the cases \((T,e\bmod4)=(12,3),(13,1)\) among others. [Zabelia](../zabelia/README.md) proves that both must reach depth 18 with one of two prefix pairs. [Allium](../allium/README.md) proves that the next pair lies in a list determined by the depth modulo four.

By induction **bor_path** carries this restriction to every depth up to \(m\). At the last depth it gives \(q-1=C+Y\) for \(C=49\cdot2^{m-6}\) and \(0\le Y\le7\). Hence \(16(q-C)^2\le1024\), contradicting [Scilla](../scilla/README.md), which requires \(16(q-C)^2>q+C\). This uses no upper bound on the length of the word.

[Integer checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
