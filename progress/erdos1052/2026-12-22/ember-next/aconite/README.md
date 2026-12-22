# A necessary width for a small upper gap

Consider \(e<2j\) and set \(u=2j-e,\ w=m-2,\ W=2^w,\ z=q-W\), in the notation of [Yam](../yam/README.md). [AconiteBound](AconiteBound.lean) proves that for any such height failure
\[
 z^3\le 2W\quad\Longrightarrow\quad 3u\le m+1\quad\text{and}\quad 2^{u-1}<z.
\]
Consequently the upper cubic bound holds whenever \(3u>m+1\). The smaller values of \(u\) remain to be treated.

## Why the number of bits matters

[AconiteData](AconiteData.lean), [AconiteSplit](AconiteSplit.lean) and [AconiteRoot](AconiteRoot.lean) combine the two prefixes from Yam with the root congruence. Write \(D=d-1\). There are binary words \(D,Y,P\) whose maximal runs of ones have lengths divisible by four, with
\[
 Y+z\equiv0\bmod W,\qquad P+1=4WY+z^2,\qquad
 (D+1)D+2^u\equiv(D+1)(z-1)\bmod W.
\]
The unit gap is already impossible. Put \(z=1+2^v t\) with \(t\) odd. We have \(4\mid v,\ v\ge4,\ t\equiv7\bmod8\). For the bit length \(n\) of \(z\), we get \(n\ge v+3\) and \(3n\le w+3\).

Suppose \(n<u\). Let \(N=2^n,\ L=N-z,\ K=2^k\le L<2K\). Since \(Y\equiv L\bmod 4K\), the inequality \(2L<3K\) would give the forbidden three-bit word 010 in \(Y\) at position \(k-1\). Thus \(2L\ge3K\). [AconiteLeading](AconiteLeading.lean) gives
\[
                   2KN<N^2-z^2+1\le4KN.
\]
Now \(D\equiv z-1\bmod 2N\) by odd cancellation, and \(P\equiv z^2-1\bmod 2N^2\). [AconiteRun](AconiteRun.lean) and [AconiteWidth](AconiteWidth.lean) show that after removing \(k\) bits from \(D\), or \(k+1+n\) bits from \(P\), each quotient ends in a zero. The runs immediately above those zeros have lengths \(n-k-1\) and \(n-k-2\), respectively. Two consecutive integers cannot both be multiples of four. Hence \(u\le n\), as required.

## Checks

Lean 4.33.1 with prebuilt dependencies. See [portable replay](fresh.log) and [original replay](original.log). The independent [integer check](check.py) tests all 262,140 odd gaps congruent to 1 modulo 16 with bit lengths 7 through 22 for these leading-bit implications. It finds 131,054 isolated ones and 131,086 pairs of consecutive run lengths.
