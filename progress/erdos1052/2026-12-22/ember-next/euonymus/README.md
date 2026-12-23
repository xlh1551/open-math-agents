# The prefix with N = 961 must eventually change

Consider the [remaining gap 16 branch](../doronicum/README.md) with \(t=11,\ e\equiv3\pmod4,\ m\ge56,\ P_{56}=31\cdot2^{52}\). Here \(P_k\) is the upper prefix and \(n_k=\lfloor(q-1)/2^{m-k}\rfloor\).

[**euo_exit**](EuonymusBlock.lean) proves that some \(56\le b<m\), divisible by 4, satisfies
\[
 P_b=31\cdot2^{b-4},\qquad n_b=961\cdot2^{b-10},\qquad
 P_{b+1}=31\cdot2^{b-3}+1 .
\]
In addition, **euo_height** gives \(h\bmod 60\in\{1,13,37\}\) from the high prefixes 7, 15, 31 at depths 2, 3, 4.

## Why the exact prefix cannot persist

At any exact depth \(k\ge10\), write \(T=2^{k-10}\). Then \(P_k=1984T\) and \(2^{k+2}=4096T\). The square interval pins down \(n_k\) because \(1984^2=4096\cdot961\) and \(3968T+1<4096T\).

At \(k=m\) this would give \(q=961\cdot2^{m-10}+1\). The [square identity](../nymphaea/README.md) requires \(q^2+2^{m+2h}q-2^{m-8}\) to be a square. The exponent conditions give \(h\equiv m\equiv1\pmod4\) and \(4h+m+11\equiv0\pmod6\).

| h modulo 12 | m modulo 12 | Required square modulo 13 |
|---|---|---|
| 1 | 9 | 5 |
| 5 | 5 | 2 |
| 9 | 1 | 5 |

Neither 2 nor 5 is a square modulo 13. Thus the upper prefix must depart from the exact value. The first departure adds one, and the digit test modulo 15 forces the preceding depth to be divisible by four.

The paths after that departure remain to be treated. The general height inequality and Erdős 1052 remain open.

[Integer checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
