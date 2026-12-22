# A second bound on the size of the zero gap

For any lower-side failure, keep \(u=e-2j\), \(g=e+4-4h\). Under the [Thistle](../thistle/README.md) hypotheses

\[
u<2w\le2u,\quad 0<A\le2^p,\quad
d\equiv\pm A\pmod{2^w},\quad 4p+g\le u,
\]

[TulipWidth.lean](TulipWidth.lean) gives
\[
\boxed{17w+3\le10u}.
\]
The bound applies to prime and composite exponents. No assumption guarantees that a general failure has such a small residue.

## Proof

Sweetpea excludes the negative sign. Write \(n=\nu_2(d-A)\), \(l=\nu_2(d-1)\), and \(2m=u+g\). We know \(w\le n\), \(l+4\le p\) and \(3l<m\). Put
\[
p=l+a,\quad n=3l+b,\quad m=3l+c,\quad 2n=u+l+r.
\]
Thistle gives \(r\in\{0,1\}\). Then \(c\ge1,\ a\ge4,\ 2a+c+r\le2b,\ u+r=5l+2b\). Furthermore \(u\) is odd and \(m\) is even by the width phase \(j\equiv1\pmod4\).

If \(2p\ge3l\), then \(u\ge6l+3\). For \(r=1\), \(l\) is even and \(u=6l+3\) would force \(g=3\) and \(m\) odd. Thus \(u\ge6l+5\) in this case. Together with \(u\ge4(l+4)+3\) these inequalities give \(17n+3\le10u\) directly.

Otherwise set \(x=2^l\) and write
\[
A=1+xz,\qquad d=A+x^3 B,\qquad
q=Q+x^3t,\qquad Q=(A-2)(A-1)+1.
\]
We have \(z<2^a\), \(z\) odd and \(15\mid z\). The word \(B\) is even and legal because it begins at a zero bit of \(d-1\). Also \(AQ=1+(A-1)^3\), so \(q\equiv Q\pmod{x^3}\). [Ginger](../ginger/README.md) gives \(q>2^{m-2}>Q\), hence \(0<t<2^c\).

Expanding \(dq\equiv1\pmod{2x^4}\) gives
\[
Bq+t+z^3+xzt\equiv0\pmod{2x}.
\]
Thus \(t\) is odd. Since \(q\equiv1\pmod x\), this simplifies to \(B+t+z^3\equiv x\pmod{2x}\). If \(t+z^3<x\), the low block \(x-t-z^3\) is separated from higher digits of \(B\) by a zero. Every legal isolated block is divisible by three, so \(t\equiv x\pmod3\). Yet Tamarisk gives \(x^3t\equiv2^u\pmod{15}\), and \(2^u\equiv-1\pmod3\) whereas \(x^4\equiv1\pmod3\). This proves the [key inequality](TulipIsolate.lean)
\[
2^l\le t+z^3.
\]

For \(r=0\) take \(k=b-1\). For \(r=1\), \(l,m,c\) are even. The same congruence modulo 15 forces \(t\equiv2\) or \(8\), so odd \(t\ge17\) and \(c\ge6\). Take \(k=b-4\) in this case. Both choices give \(z<2^k\), \(t<2^{2k}\), so
\[
2^l\le t+z^3<2^{3k}.
\]
Thus \(l\le3b-4\) for \(r=0\) and \(l\le3b-13\) for \(r=1\). Substitution gives the stated bound even with \(n\) in place of \(w\).

## Checks

The twelve Lean modules report fifteen theorems. Each replay uses a new output directory with prebuilt dependencies. The separate check.py tests the congruences, the isolated-block contradiction and the two endpoint calculations. See the [guide](INDEX.md) for the cumulative results.
