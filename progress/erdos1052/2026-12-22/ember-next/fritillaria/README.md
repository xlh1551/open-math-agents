# A bound for nonintegral ratios and the next bit for integers

Let \(e,d\) be a restricted failure, \(u>2g,\ N=\lfloor j/u\rfloor+1,\ L=2N+1\), and \(r\) any [Muscari](../muscari/README.md) saving. Suppose \(dB\equiv z\bmod 2^t\) with \(0<B<z\le2^p\) and \(B\nmid z\). Then
\[
            2u^2+u\min(4t,u)+12ur < (3e+u)g+4uLp .
\]
There is no lower bound on \(t\). The theorem **fr_fraction** in [FritillariaValue](FritillariaValue.lean) uses [Echium](../echium/README.md). Failure would give \(B^L\mid z^L\), hence \(B\mid z\).

For the remaining case \(B=1\), let \(v=u-2m\). Under the hypothesized violation with \(T=z^L\), **fr_value** proves
\[
             t\le v,\qquad d\equiv z\bmod 2^v,\qquad
             d\not\equiv z\bmod 2^{v+1}.
\]
Indeed \(z^L\equiv d^L+2^v d a^2\bmod 2^{v+1}\). The coefficient \(d a^2\) is odd. An odd power determines its odd base modulo every power of two, as shown by induction in **fr_power**. The integer bound still requires a size comparison.

[Arithmetic checks](check.py) test odd powers and the next bit. The [portable](fresh.log) and [original](original.log) replays check the Lean statements.
