# Short positive residues and binary digits

For a [restricted failure](../camellia/README.md) write \(u=|e-2j|,\ g=e+4-4h,\ N=\lfloor j/u\rfloor+1\) and assume \(u>2g\). For all \(t,p\ge0\) and every [permitted saving](../muscari/README.md) \(r\), including zero, [IndigoferaPositive](IndigoferaPositive.lean) proves
\[
 \boxed{2u^2+u\min(4t,u)+12ur < (3e+u)g+4u(2N+1)p}
\]
under either of the following hypotheses.

* **igf_weighted** assumes \(dB\equiv z\bmod 2^t\) with \(0<B<z\le2^p\). This allows even denominators and common factors.
* **igf_suffix** assumes \(d\bmod 2^t\le2^p\), including the unit residue. Thus **igf_digits** gives \(d\bmod 2^t>2^p\) whenever the reverse weak inequality holds with \(r=0\).

The result restricts how short a positive residue can be at a given precision. For \(4t\le u\), each bit of precision beyond \((2N+1)p\) adds \(4u\) to the effective left side. The restriction can be vacuous when \(p\) is large.

## How the cases fit together

[Fritillaria](../fritillaria/README.md) handles \(B\nmid z\). For \(z=Bx\), write \(B=2^f c\) with \(c\) odd. Cancelling gives \(d\equiv x\bmod 2^{\max(t-f,0)}\) and \(1<x\le2^{p-f}\). [Hippeastrum](../hippeastrum/README.md) applies with these smaller parameters. The loss in the precision term is at most \(4uf\), while the reduction in the right side is \(4u(2N+1)f\). [Zauschneria](../zauschneria/README.md) handles the unit suffix and the zero-length sample.

The general height estimate and Erdős 1052 remain open. See the [arithmetic tests](check.py), [portable replay](fresh.log) and [original replay](original.log).
