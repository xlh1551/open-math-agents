# Ruling out a late quadratic correction

For any putative small gap in the [Fuchsia reduction](../fuchsia/README.md), [JoyweedCompare](JoyweedCompare.lean) proves \(u<L\). Here \(e=2j+u\), while \(L\) is the third set bit of \(z=q-W\), counted from the right. [Ixia](../ixia/README.md) excludes equality. This stage treats \(u>L\).

## First cut

Write \(V=2^v,\ A=1+V,\ s=1+2^i f,\ p=u-L>0\), and \(\delta=Ad-1\). Now \(\nu_2(\delta)=L\). [Heliotrope](../heliotrope/README.md) gives \(\delta=2^L(AX+2^r)\) with \(X\) a legal word, \(0<r<v,\ r\equiv3\pmod4,\ L>2v\). After division, [JoyweedSetup](JoyweedSetup.lean) obtains
\[
 AX+2^r\equiv2^p d^2-sd\pmod{2^{w-L}},\qquad
 X+1\equiv2^p-2^i f-2^r\pmod V .
\]
The three orders are distinct since \(p\) is even and \(i\equiv1\pmod4\). The minimum is visible as \(r<v\). Since \(4\mid\nu_2(X+1)\), we must have \(4\mid p\) and \(p<\min(i,r)\).

## Second cut

Let \(a=\min(i,r)\). [JoyweedSplit](JoyweedSplit.lean) gives \(X+1=2^p+2^a X'\) with \(X'\) legal. The low part \(2^p-1<2^{a-1}\) puts a zero immediately below the cut. If \(i<r\) then \(X'+f\) has order \(r-i\equiv2\pmod4\), contradicting [the two-word rule](../galanthus/README.md).

If \(r<i\), set \(J=2^r(X'+1)\). Its order must be 3 modulo 4. [JoyweedExpand](JoyweedExpand.lean) gives
\[
 A^2J\equiv1-s+2V+2^p A(d^2-A)\pmod{2^{v+p+1}}.
\]
Indeed \(v+p+1\le 2v<L<w-L\), so \(V^2,\ s\delta,\ 2^rAV\) vanish. [Squaring](JoyweedSquare.lean) gives \(d^2\equiv1\pmod{2V}\) and the last surviving term has order \(v+p\equiv0\pmod4\). If \(i\ne v+1\) the first group has smaller order \(\min(i,v+1)\equiv1\pmod4\). When \(i=v+1\) it equals \(2V(1-f)\). It vanishes for \(f=1\) and otherwise has order 2 modulo 4 by the fifth-bit constraint. No minimum can be 3 modulo 4.

## Verification

[Arithmetic checks](check.py) cover 9,900 synthetic roots with even quotient, 600 second cuts and 120 cases with \(i=v+1\) in the second branch. Local Lean 4.33.1 replays used prebuilt [portable](fresh.log) and [original](original.log) dependencies.
