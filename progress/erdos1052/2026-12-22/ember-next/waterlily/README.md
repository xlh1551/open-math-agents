# Separation from the upper endpoint of the quotient range

For a possible failure of the height estimate set \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(u=|e-2j|\) and \(2m=e+u+4-4h\). Write \(D=2^j-d\). The quotient is \(q=(2^uD^2+1)/d\) on the lower side \(2j\le e\) and \(q=(D^2+2^u)/d\) on the upper side \(e<2j\).

[WaterlilySquare](WaterlilySquare.lean) proves on both sides
\[
2^{m-2}<q<2^m,\qquad (2^m-q)^2>2^m .
\]
This rules out an interval of growing length with no rational approximation assumption. The input records are Sweetpea and EustData. The range is stored by [WaterlilyData](WaterlilyData.lean).

## Reading a prefix from a square comparison

Put \(X=2^{j-h}\), \(A=2^j\), \(W=2^{m-2}\). The Lantana balance gives \(MX^2=AW,\ Aq=MD^2+T\) for \(T=C+qD>0\). Here \(C=1\) on the lower side and \(C=2^u\) on the upper side. The [error estimate](WaterlilyError.lean) gives \(R^2T<A\) for any \(R=2^v,\ v\le 2m+3\). Indeed \(T\le(2q+1)X\) and \(5m+8<h\).

If \(L^2W<R^2q<(L+1)^2W\), the first strict inequality has integer slack at least one. Multiplication by \(A\) leaves enough room for \(R^2T\), giving [the comparison](WaterlilyLocate.lean) \(LX<RD<(L+1)X\). This determines a [binary prefix](WaterlilyPrefix.lean) of \(d-1\),
\[
P=\lfloor(d-1)/2^{j-h-v}\rfloor=2^hR-L-1 .
\]
If \(P\) is even, the Ivy grammar forces \(15\mid P\).

## Applying the comparison

Let \(U=2^m,\ z=U-q\) and suppose \(z^2\le U\). Taking \(R=2U,\ L=2(U+q)-1\) gives [the required inequalities](WaterlilyTop.lean). The prefix is even and \(h\equiv1\bmod4\). Hence \(15\mid z\) by [WaterlilyResidue](WaterlilyResidue.lean). This contradicts the [phase table](WaterlilyTable.lean) for the two quotient formulas. On the lower side the contradiction is already visible modulo 3, and on the upper side modulo 5.

Run `python3 -B check.py` to test both phase tables, the interval inequalities and the prefix formula independently. See [the proof guide](INDEX.md).
