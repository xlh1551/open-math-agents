# Reading the first three set bits of a small gap

On the lower side \(2j\le e\), let \(u=e-2j\), \(w=m-2\), \(W=2^w\), and \(z=q-W\) as in [Celandine](../celandine/README.md). Assume a height failure, \(3w\le4u+5\) and \(z^2\le W\). [DelphiniumReduction](DelphiniumReduction.lean) gives
\[
 z=1+2^v+2^L s,\qquad 4\le v<L,\qquad v\equiv0,\quad L\equiv1\pmod4,\quad
 2L<w,\quad s\ \text{odd}.
\]
This necessary pattern is a step toward excluding the entire square-root range.

## Two square comparisons

The cubic bound rules out \(z=1\). Take \(R=4W\), \(N=R+2z\). The difference \(N^2-R^2q/W=4z^2\) lies strictly between 0 and \(2N-1\). [DelphiniumPrefix](DelphiniumPrefix.lean) and [DelphiniumRead](DelphiniumRead.lean) therefore read the prefix \(2Y\) of \(d-1\), with \(Y=2W(2^h-1)-z\). Both \(Y\) and \(d-1\) have all their maximal runs of ones of length divisible by four.

Since \(z\) is odd, write \(z=1+2^v t\) with \(t\) odd. [DelphiniumOdd](DelphiniumOdd.lean) proves \(v\ge4\) and \(4\mid v\) using \(W\mid Y+z\). If \(t=1\), write \(V=2^v,\ W=V^2T\), and take
\[
        R=16V^2T^2,\qquad M=R+8T(V+1).
\]
[DelphiniumCompare](DelphiniumCompare.lean) locates \(R^2q/W\) strictly between \((M-3)^2\) and \((M-2)^2\). [DelphiniumTwo](DelphiniumTwo.lean) reads \(2^hR-M+2\) as a prefix, impossible because the last three bits are 010.

## Where the third bit can occur

For \(t>1\), write \(t=1+2^{L-v}s\) with \(s\) odd. By [DelphiniumRun](DelphiniumRun.lean) and [DelphiniumBits](DelphiniumBits.lean), the run above position \(v\) has length \(L-v-1\). This proves the claimed residue of \(L\). [DelphiniumData](DelphiniumData.lean), [DelphiniumRoot](DelphiniumRoot.lean) and [DelphiniumTop](DelphiniumTop.lean) give two further restrictions that involve the same \(s\).
\[
 (1+2^v)(d+2^L s)\equiv1\bmod 2^r\quad(r\le\min(u,L+v)),\qquad
 \lfloor Y/2^L\rfloor+1+s\equiv0\bmod 2^{w-L}.
\]

## Checks

Local Lean 4.33.1 with prebuilt dependencies. See the [portable replay](fresh.log), [original replay](original.log) and [integer check](check.py). The latter checks 154,423 first square comparisons, 10,085 second run lengths and 4,840 comparisons for two-bit gaps.
