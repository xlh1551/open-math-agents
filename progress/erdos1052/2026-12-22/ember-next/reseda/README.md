# Keeping the residue through the weighted descent

Suppose the restricted height estimate fails. Use \(j,u,k,q,g\) as in [Muscari](../muscari/README.md). Put \(n=\lfloor j/u\rfloor,\ N=n+1,\ w=j\bmod u,\ m=\min(w,u-w)\). Take any permitted saving \(r\) from Muscari.

[The weighted run](ResedaReverse.lean) retains \(q^nY\equiv-1\pmod{2^u}\) as well as the size bounds. With \(qX-Y=2^wz\), multiplication by \(d^N\) and the inverse \(qd\equiv1\pmod{2^u}\) give
\[
                          X+d^N\equiv0\pmod{2^w}.
\]
[The weight bound](ResedaWeight.lean) uses \(P^2\le 2^{g-2}Q^2\) in both cases, giving \(2r+2N\le Ng\).

[The terminal coordinates](ResedaTerminal.lean) have \(1+ab=2^mT<2^V,\ qT=2^{u-2m}a^2+b^2\), with \(a<2^A,\ b<2^C,\ V=A+C=Ng-2r\ge2N\). On the left \(a=X\), and on the right \(b=X\). [The application](ResedaData.lean) gives these properties simultaneously for the same coordinates. This is the input for comparing the bound to the trailing zeros of \(d-1\).

[Independent checks](check.py) test the reverse congruence in 20,000 integer examples and verify 24,000 maximal savings. See [portable](fresh.log) and [original](original.log) replays.
