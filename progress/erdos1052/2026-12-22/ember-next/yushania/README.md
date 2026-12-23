# Upper gaps below 24

In the [restricted case](../camellia/README.md) suppose \(4h+\lfloor\log_2e\rfloor>e+15\) and \(e<2j\). Put \(\delta=2e-4h-2j\). The theorem **yus_width** in [YushaniaWidth](YushaniaWidth.lean) gives

| \(e\bmod4\) | Possible gaps \(\delta<24\) | With \(e<2^{2534}\) |
|---|---|---|
| 1 | 10, 18, 20 | 18, 20 |
| 3 | 0, 8, 16, 18 | 16, 18 |

In particular **14 and 22 are excluded**. The other entries are necessary possibilities. Existence is unknown. Every remaining gap below 16 requires \(h\equiv1\pmod{1260}\) and \(e\ge2^{2534}\) by [Weigela](../weigela/README.md).

## Why the six searches apply

Write \(T=m+1-u\) for the [Endive](../endive/README.md) parameter. The equalities \(2m=u+g,\ g=e+4-4h,\ u=2j-e\) imply \(\delta=2T-6\). [Leucadendron](../leucadendron/README.md) covers \(T\le9\).

The two prefixes start in the [Xanthosoma](../xanthosoma/README.md) ranges at depth 2, and each step adds one binary digit to each. **yus_node** proves the tests at each step, applying the low residue only once its shift is valid. At an early endpoint \(k=m\), **yus_end** shows all five square conditions using [Nymphaea](../nymphaea/README.md). Since \(q\) is odd, \(n_m=q-1\) is even. The stronger check \(8\mid n_m\) is used when \(u\ge3\), equivalently \(m\ge T+2\).

By induction, **yus_walk** forces every genuine record to survive the finite search. This contradicts each of the six kernel checks for the eliminated cases. No bound on \(m\) is assumed.

[Independent checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
