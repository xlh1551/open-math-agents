# Equality in the central range

Keep the hypotheses of [Torenia](../torenia/README.md), including the assumed failure of the combined estimate, and suppose \(u\le3m+2\). Write \(v=u-2m\), \(l=\nu_2(d-1)\), \(V=A+C\), \(s=\lfloor\log_2 e\rfloor\).

[The central estimate](UnciniaScale.lean) gives \(3V\le u+2l\). On the left the correction to the right side is at most \(2g/u<1\). The right side orientation already gives the estimate. Since \(l<m\), [Sedum](../sedum/README.md) would give \(V>l+m\) if \(l<v\), contradicting this bound. Consequently \(v\le l\). We have \(T\equiv1\bmod 2^v\) and \(0<T<2^v\), forcing \(T=1\).

[The norm](UnciniaScale.lean) now forces \(v=l\). Otherwise \(q\equiv1\bmod 2^{v+1}\) by the inverse, while the squares in the norm give \(q\equiv1+2^v\bmod 2^{v+1}\).

[The size comparison](UnciniaScale.lean) gives \(6s<l\) and \(\max(l,A)+s+4\le i=\min(2l,m)\). Thus for \(0\le L\le3N\),
\[
                     L(a+1)+N2^l<2^i .
\]
The next step is to use the first-order expansion of the reverse congruence at this precision.

[Arithmetic checks](check.py) test both endpoints of the interval for \(m\) and the norm residue. See [portable](fresh.log) and [original](original.log) replays.
