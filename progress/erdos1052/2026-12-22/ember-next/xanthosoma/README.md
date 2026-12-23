# Six finite prefix searches

[XanthosomaPeriod](XanthosomaPeriod.lean) checks the following six searches by Lean kernel reduction. Here \(w=e\bmod4\), \(T=m+1-u\), and the upper-side gap \(\delta=2e-4h-2j\) equals \(2T-6\).

| T | w | Gap | First empty depth |
|---|---|---|---|
| 10 | 1 | 14 | 44 |
| 10 | 3 | 14 | 25 |
| 11 | 1 | 16 | 34 |
| 13 | 3 | 20 | 44 |
| 14 | 1 | 22 | 44 |
| 14 | 3 | 22 | 42 |

The depths come from the [integer replay](check.py). Each Lean check uses the common cutoff 44. It starts at depth 2 with all 15 height residues congruent to 1 modulo 4, \(4\le P_2<8\), and \(0\le n_2<4\).

Each pair satisfies the [square and high digit tests](../jasione/README.md) and the [high prime tests](../nymphaea/README.md). The low digit test applies only when \(k+1\ge T\). A word may stop early if the endpoint passes all five square tests as well as the grade, residue and parity checks. The stronger \(8\mid n_k\) check applies only when \(k\ge T+2\).

The reduction from an actual failure to such a path requires a separate proof.

[Portable replay](fresh.log) · [Original replay](original.log)
