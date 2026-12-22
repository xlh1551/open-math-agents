# Negative remainders and a restriction modulo 15

Suppose there is a [lower height failure](INDEX.md) with \(u=e-2j,\ g=e+4-4h,\ 2m=u+g\). For \(2w<u,\ A\le2^p,\ 2^w\mid d+A\), [nast_height](NasturtiumResult.lean) proves
\[
 15\nmid A\quad\Longrightarrow\quad 3w\le 3p+u+g.
\]
The stronger structural conclusion in the same file is that \(3w>3p+u+g\) forces both \(15\mid A\) and \(4\mid v_2(Aq+1)\), where \(dq=1+2^u(2^j-d)^2\). The [earlier estimate](../sweetpea/SweetpeaWidth.lean) applies above the halfway point.

## Five coefficients suffice to obtain a modular root

Assume \(3w>3p+2m\). Write \(n=v_2(Aq+1),\ X=2^n,\ aX=Aq+1\). Then \(a\) is odd. [The inverse relation](NasturtiumOrder.lean) gives \(n\ge w\) and \(2n<u\). Indeed if \(2n\ge u\), then \(2^{\lfloor u/2\rfloor+1}\mid d+A\), so the earlier estimate gives \(u<4p+g\) in contradiction with \(2w<u\) and the strict inequality above.

Put \(t=u-2n,\ c=2^t A^2\). Define \(S=\sum_{i=0}^4 F_iX^i\) with
\[
 (F_0,F_1,F_2,F_3,F_4)=(1,a,a^2+c,a^3+3ac,a^4+6a^2c+2c^2).
\]
[Expansion](NasturtiumSeries.lean) gives \((1-aX)S\equiv1+cX^2 S^2\bmod X^5\). Therefore \(-AS\) and \(d\) satisfy the same quadratic \(qy\equiv1+2^u y^2\bmod X^5\), since \(5n\le j\). Because \(q\) is odd and \(X^2\mid 2^u\), agreement modulo \(X^r\) implies agreement modulo \(X^{\min(r+2,5)}\). [Three steps](NasturtiumLift.lean) starting at \(r=0\) give [\(X^5\mid d+AS\)](NasturtiumSolution.lean).

## Three complete blocks and one more bit

For \(L=2^{p+m-w}\), [the size estimates](NasturtiumScale.lean) give \(a\le L,\ 8c\le L^2,\ F_2<2L^2\). Thus \(AF_i<X\) for \(0\le i\le2\). Write \(x_i=\lfloor(d-1)/X^i\rfloor\). [Reading a block](NasturtiumRead.lean) gives \(x_i\bmod X=X-1-AF_i\) for those three indices. The four \(x_0,\ldots,x_3\) are even by oddness of \(AF_i\) and the root congruence. [The binary rule](NasturtiumDigits.lean) implies they are each divisible by 15. Consequently
\[
 A\equiv Aa\equiv A(a^2+c)\equiv X-1\pmod{15}.
\]
This forces \(Ac=2^t A^3\equiv0\bmod15\), so [\(15\mid A\) and \(4\mid n\)](NasturtiumResidues.lean).

The [retained prefix](NasturtiumPrefix.lean) includes the congruence for the two remaining blocks. If \(4w>4p+3m\), then \(F_3<2L^3\) also gives \(AF_3<X\). These extra data permit further analysis of the multiples of 15.

## Verification

Ten Lean 4.33.1 modules give 21 theorem reports. With the [pinned dependencies](../camellia/README.md), extract the Xeranthemum base and latest additions and run `bash ember-next/nasturtium/verify-all.sh`. [Independent checks](check.py) compare 9,280 synthetic roots against coefficient recurrences and repeated modular substitution. Of those roots, 2,973 allow four blocks to be read and 828 allow five. Of 3,600 rows modulo 15, the 60 satisfying all three block equations have \(A\equiv0\bmod15\) and \(n\equiv0\bmod4\). These are local arithmetic checks.
