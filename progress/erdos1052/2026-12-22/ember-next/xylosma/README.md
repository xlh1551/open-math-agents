# A cubic gap above the lower endpoint

Suppose a possible height failure lies on the lower side \(2j\le e\). In the Sweetpea notation take \(2m=e+(e-2j)+4-4h\), \(q=(2^{e-2j}(2^j-d)^2+1)/d\) and \(W=2^{m-2}\). Then
\[
(q-W)^3>2W .
\]
[XylosmaCube](XylosmaCube.lean) also gives both gaps for every prime failure, combining the result with \((2^m-q)^2>2^m\) from [Waterlily](../waterlily/README.md).

## Two nested even prefixes

Write \(q=W+z\). Assume \(z^3\le2W\). The case \(W=1\) contradicts oddness of \(q>W\). Otherwise \(z\) is odd.

Choose \(R=8W^2,\ N=8W^2+4Wz-z^2\). The [exact difference](XylosmaInterval.lean) is
\[
R^2q-WN^2=W(8Wz^3-z^4).
\]
It lies strictly between zero and \(W(2N+1)\), so the [prefix formula](XylosmaRead.lean) gives the even prefix \(P=2^hR-N-1\) of \(d-1\).

Set \(Y=2W(2^h-1)-z\). Then [XylosmaDecompose](XylosmaDecompose.lean) proves
\[
P=4WY+z^2-1,\qquad \left\lfloor P/(2W)\right\rfloor=2Y.
\]
Here \(0\le z^2-1<2W\). Both \(P\) and the shorter prefix \(2Y\) are even. Thus the grammar forces \(15\mid P\) and \(15\mid Y\). With \(h\equiv1\bmod4\), [these restrictions](XylosmaNested.lean) give
\[
q\equiv3W\pmod{15},\qquad (2W)^2\equiv1\pmod{15}.
\]

[The phase table](XylosmaExclude.lean) excludes all lower-side rows. Applying these two congruences alone to the upper side leaves \((j\bmod4,u\bmod4)=(1,3),(3,1)\). No upper-side cubic gap is asserted here.

Run `python3 -B check.py` for independent checks of both phase tables and the nested prefix arithmetic. See [the proof guide](INDEX.md) for the assumptions and earlier bounds.
