# When the norm determines an exact power

Suppose the short residue bound in [Draba](../draba/README.md) fails with \(dB\equiv z\bmod 2^t\), \(0<B<z\le2^p\). Write \(L=2N+1,\ i=\min(t,u-2m)\).

[EchiumNorm](EchiumNorm.lean) proves that the remainder \(w\) must satisfy \(w+m=u\), and that
\[
                       T B^L=z^L .
\]
In particular \(B=1\) forces \(T=z^L\).

The reason is that \(T2^{Lp}<2^i\). On the left, the product and norm would give \(Tz^{2N}\equiv zB^{2N-1}\bmod 2^i\). Both expressions are below the modulus and the first is strictly larger. On the right the reverse congruence gives \(T\equiv d^L\bmod 2^i\), so multiplication by \(B^L\) gives the claimed equality by the same size bound.

This rules out a nonintegral ratio \(z/B\) by divisibility. The integral case still requires additional estimates. [Arithmetic checks](check.py) exercise both modular identities without requiring the size conditions. The [portable](fresh.log) and [original](original.log) Lean replays check the full argument.
