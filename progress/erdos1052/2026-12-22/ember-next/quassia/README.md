# The gap is determined by the exponent near the width limit

Let \(s=\lfloor\log_2 e\rfloor\), \(t=\lfloor\log_2 s\rfloor\), \(u=|e-2j|\), \(g=e+4-4h\) and \(\Delta=(3e+2u)g-2u^2\). Suppose the restricted height inequality fails and
\[
                    s\ge128,\qquad \Delta\le Bu,\qquad B^6\le e.
\]
Set
\[
       a=\left\lfloor\frac{2s-21-3(t+1)}6\right\rfloor,\qquad
       Z=2^{\lfloor\log_2(a+2)\rfloor}.
\]
Then [the gap satisfies](QuassiaResidue.lean)
\[
                \boxed{g=e\bmod(1260Z),\qquad
                \lfloor s/4\rfloor+4\le a+4\le g\le s-12.}
\]
In particular, any two such failures at the same exponent have the same height, even if their bounds \(B\) differ. Moreover all \(a+1\) numbers \(2^i(2^h-2)+1\), \(0\le i\le a\), are prime. For instance \(s=128\) gives \(a=35,\ Z=32\), so the residue modulo 40,320 must lie between 39 and 116.

## Proof

We have \(g<B,\ B\ge4,\ u^2\le2es\). Hence \(E=(3e+u)g-2u^2+12u\le(B+12)u\le4Bu\). [The sixth-power estimate](QuassiaScale.lean) gives
\[
 (2^{a+1}E)^6\le2^{6a+21}e^4s^3\le e^6
\]
using \(6a+21+3(t+1)\le2s\) and \(2^s\le e\). Also \(s\ge16(t+1)\) gives \(a\ge\lfloor s/4\rfloor\).

[Apply Nigella](QuassiaWindow.lean) to get \(5e<(2^g-1)E\), so \(g\ge a+4\). The chain from [Orlaya](../orlaya/README.md) forces \(Z\mid h-1\). [Plumeria](../plumeria/README.md) gives \(315\mid h-1\). These divisors are coprime, so \(1260Z\mid e-g=4(h-1)\), and \(0<g<1260Z\) gives the claim.

The hypothesis uses \(B^6\le e\) at the exponent itself. The counting theorem in [Iberis](../iberis/README.md) uses \(B^6\le N\) on an interval \(e\le N\). The restriction above leaves interior widths open.

[Independent tests](check.py) cover 99,873 choices of \(s\) for the length and residue calculations and 3,969 integer size comparisons. See [portable](fresh.log) and [original](original.log) replays.
