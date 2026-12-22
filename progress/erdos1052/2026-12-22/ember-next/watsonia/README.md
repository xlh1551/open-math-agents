# Only the right orientation with a unit can remain

Assume a violation of the proposed combined bound, as in [Torenia](../torenia/README.md). [Vinca](../vinca/README.md) gives \(3m+3\le u\).

[The outer case](WatsoniaUnit.lean) gives \(A<l\) by combining the bound for \(3Vu\) with \(2m<V+2A\). At \(m\le2\) use \(A<m\) and \(l\ge3\) directly. Modulo \(2^{A+1}\) the first coordinate is \(+1\) or \(-1\). Since \(0<a<2^A\), only the right orientation and \(a=1\) are possible.

Write \(H=2^m\). Then \(b=HT-1\) and \(d^N+HT\equiv1\bmod 2^w\) with \(w>m\). The norm gives odd \(T\), forcing \(l\le m\) by reduction modulo \(2^{m+1}\). The size bounds now imply \(u<10m\) and \(V<4m\). Together with the [Iris obstruction](../iris/IrisObstruction.lean) this gives
\[
                       H<T<H^3.
\]
Consequently \(qT=2^{u-2m}+(HT-1)^2>H^3T\), so \(6m<u+g\). These are necessary conditions for the remaining case.

The [arithmetic checks](check.py) test signs, parity and the final strict comparison. See the [portable](fresh.log) and [original](original.log) replays.
