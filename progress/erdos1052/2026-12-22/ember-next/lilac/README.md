# A second binary prefix with a controlled rounding error

This is a tool for the side \(e<2j\) of the [restricted height problem](../camellia/README.md). Put \(W=2^w=2^{m-2}\) and \(z=q-W\). Assume the [Waterlily reading rule](../waterlily/README.md), odd \(w,q\), \(0<z<N=2^n\), \(z^2\le W\), and \(2n\le w+1\). Suppose a legal word \(Y\) satisfies \(Y+z=2W(2^h-1)\).

[LilacSecond](LilacSecond.lean) obtains a second integer \(T\) satisfying the prefix rules to width \(n\), with
\[
            4NT<2z^2<4NT+5N .
\]
This bound keeps the rounding error below \(5/4\). For example \(n=12,\ w=23,\ z=2161\) gives \(x=N-z=1935\), with binary expansion \(11110001111\). The second comparison gives \(T=569\), although \(\lfloor z^2/(2N)\rfloor=570\). The value 569 already fails the residue test modulo 15. This is an arithmetic example of a rounding error.

## Comparing squares

Let \(c=2W/N,\ R=2Wc,\ M=c(2W+z),\ U=4Wc^2q\). Then \(WU=R^2q\) and \(M^2=U+c^2z^2\). Since the order of \(U\) is odd, [LilacBracket](LilacBracket.lean) takes \(a=\lfloor\sqrt U\rfloor\) with both comparisons strict. Setting \(T=M-a-1\), we get
\[
 T(M+a+1)<c^2z^2<(T+1)(M+a).
\]
[LilacRatio](LilacRatio.lean) uses \(M+a+1\ge2Nc^2\). When \(2N(T+1)<z^2\), it also uses \(2cz(T+1)<cW\), from \(z^2\le W\) and \(z<N\). This gives the stated error bound in all cases.

The reading rule at scale \(R\) returns a prefix of \(d-1\) equal to \(cY+T\). Because \(N\mid c\) and \(15\mid Y\), the high part is divisible by \(15N\).

## A forbidden sum

[LilacWindow](LilacWindow.lean) transfers the legal prefix conditions across any high part divisible by \(15N\). At any cut with at least four bits of room, the quotient modulo 240 lies in a list of 14 residues. No pair of entries sums to 71 through 74 modulo 240. [LilacCarry](LilacCarry.lean) proves that if two such numbers \(x,y\) satisfy
\[
 x+y+E=2^i M_*,\qquad M_*\equiv80\pmod{240},\qquad 5\cdot2^i<E\le8\cdot2^i,
\]
the sum of their quotients at bit \(i\) must have one of exactly these forbidden residues. Applying the obstruction requires constructing a cut with these properties.

[Integer checks](check.py) exercise 196,341 brackets and all 196 residue pairs. The floor differs from \(T\) in 41,958 brackets. Local Lean 4.33.1 replays use prebuilt [portable](fresh.log) and [original](original.log) dependencies.
