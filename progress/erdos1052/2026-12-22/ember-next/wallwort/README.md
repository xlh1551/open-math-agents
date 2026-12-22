# Removing cancellation from a signed binary expansion

In the [Xeranthemum setup](../xeranthemum/README.md), let \(D=2^j-d,\ L=j-h,\ u=|e-2j|,\ s=\lfloor\log_2e\rfloor\). Use a positive odd \(W\) and integers \(C,c_i\) of absolute value at most \(2^p\) with
\[
       WD\equiv C+\sum_{i<L}c_i2^i\pmod{2^L}.
\]

## Minimal support

[WallwortMinimal](WallwortMinimal.lean) takes a smallest subset of the nonzero positions preserving the exact integer sum. A nonempty zero subsum could be discarded, contradicting minimality. [WallwortReduce](WallwortReduce.lean) then sets all other coefficients to zero. In the range of the earlier gap theorem, the reduced set \(S\) still has a mark in every interval \([2T,6T)\) with \(T\ge\mathrm{xerSpan}\) and \(6T\le L\).

## A quadratic congruence

Put \(Z=\sum_{i\in S}c_i2^i\). The [polynomial identity](WallwortPolynomial.lean) uses \(2^\ell D^2+QD+Y=2^jQ\) with \(\ell\le u+s,\ |Q|,|Y|\le2^{u+s}\). Multiplying by \(W^2\) and replacing \(WD\) by \(C+Z\) gives
\[
    2^\ell Z^2+(2^{\ell+1}C+WQ)Z+(2^\ell C^2+WQC+W^2Y)
       \equiv0\pmod{2^L}.
\]
[WallwortBounds](WallwortBounds.lean) bounds the coefficient of each individual ordered pair, singleton and constant by \(2^{u+s+2p+2}\) in absolute value, before collecting any equal powers. This supplies the arithmetic inputs to the argument about isolated terms. The stronger support bound remains a separate target.

[Independent tests](check.py) cover 15,625 signed words, including 6,698 with deletions, and 10,000 polynomial substitutions. See the Lean [portable](fresh.log) and [original](original.log) replays.
