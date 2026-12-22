# How far can a short residue persist?

Use the [Tamarisk](../tamarisk/README.md) hypotheses. For a lower-side failure write \(j\) for the width, \(u=e-2j\) and \(g=e+4-4h\). Suppose \(u<2w\le2u\), \(0<A\le 2^p\), \(d\equiv\pm A\pmod{2^w}\) and \(4p+g\le u\). Then \(A>1,\ j\equiv1\pmod4\), and

\[
8w+g+12\le5u,\qquad 12w\le7u+g+4,\qquad
\boxed{5w+2\le3u}.
\]

The last inequality follows by adding the first two. [ThistleWidth.lean](ThistleWidth.lean) contains the joint statement and the more detailed valuation result. Sweetpea already excludes the negative sign.

## The binary argument

Use \(d=A+2^nX\) with \(X\) odd, \(v=2n-u>0\) and \(dY=A^2(2^j-d)^2+2^v X^2\) from Tamarisk. We know \(d\equiv1\pmod8\). Both \(d-1\) and \(Y-1\) are legal binary words, meaning every maximal run of ones has length divisible by four.

For \(i\le\min(j,n,v+3)\), the [digit calculation](ThistleDigit.lean) gives
\[
Y-1\equiv(d-1)(d^2+d+1)+2^v\pmod{2^i}.
\]
If \(A=1\), then \(n<u\) since otherwise \(1+L=q-1\) is a positive multiple of \(2^u\) smaller than \(2^u\). The bit at \(u\) in \(d-1\) is zero, so the first run must fit below it and \(n+4\le u\). At \(i=v+3\) the formula now gives a single one followed by a zero, impossible.

For \(A>1\), let \(l=\nu_2(A-1)\). We have \(3\le l<p\), \(n\ge2p+2\), and \(d-1=2^lz\) with \(z\) odd. A legal odd word starts at its low end with four ones, so \(z\equiv15\pmod{16}\) and \(l+4\le p\). Apply the formula with \(i=\min(l,v)+3\). After removing \(\min(l,v)\) low zeros, a difference of at least two between the positions leaves 1 modulo 4. The case \(v=l-1\) leaves 3 modulo 8. Neither can start a legal run. Thus

\[
l\le v\le l+1.
\]

The equality \(v=l\) leaves 6 modulo 8, which can occur in a legal word such as 30. We retain both cases. The upper bound and \(l+4\le p\) imply the first width inequality.

## A second bound by reduction modulo 3

Write \(2m=u+g\). If \(m\le3l\), the size bounds and \(l\le v\) imply \(m\le n,u\). Hence \(Aq\equiv1\pmod{2^m}\). The integer \(Q=(A-2)(A-1)+1\) satisfies \(AQ=(A-1)^3+1\), so it gives the same residue. Both \(q,Q\) are less than \(2^m\). Cancelling odd \(A\) gives \(q=Q\). Yet \(q\equiv0\pmod3\) by Tamarisk and \(Q\equiv1\pmod3\) since \(A\equiv1\pmod{15}\). Thus \(3l<m\), which gives the second width inequality.

## Verification and scope

The ten modules have sixteen theorem reports. The two local replays use precompiled dependencies. Run check.py with Python 3 for separate digit, inverse and width checks. The [guide](INDEX.md) lists earlier bounds. A general failure need not have a residue satisfying the size condition.
