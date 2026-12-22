# A width bound at every sample length

Assume a [restricted failure](../camellia/README.md), write \(u=|e-2j|,\ g=e+4-4h,\ N=\lfloor j/u\rfloor+1\) and suppose \(u>2g\). Let \(r\) be any [permitted saving](../muscari/README.md), including zero. For every \(1<z\le2^p\) and \(d\equiv z\bmod 2^t\), [HippeastrumBound](HippeastrumBound.lean) proves
\[
        \boxed{2u^2+u\min(4t,u)+12ur<(3e+u)g+4u(2N+1)p.}
\]

For \(4t\le u\), the net gain over the bound with the \(2u^2\) and \(12ur\) terms alone is \(4u(t-(2N+1)p)\). In particular the bound is useful when a short positive suffix is followed on its higher side by a long run of zero bits. The argument does not require every failure to have such a suffix. For \(4t\ge u\) see also [Begonia](../begonia/README.md). For a nonintegral ratio see [Fritillaria](../fritillaria/README.md).

## Final size comparison

Under the contrary assumption, [Draba](../draba/README.md) and [Echium](../echium/README.md) reduce to the right orientation and \(T=z^{2N+1}\). Put \(v=u-2m,\ D=\min((2N+1)p,A+C-m),\ i=\min(m,2v)\). [Gypsophila](../gypsophila/README.md) gives \(4v<u,\ z^{2N}<2^D\) and
\[
              (2N+1)z^{4N}(az^N-1)\equiv N2^v\bmod 2^i .
\]
The positive difference \(az^N-1\) is divisible by \(2^v\), so the left side is larger.

Put \(s=\lfloor\log_2 e\rfloor,\ \beta=\lfloor s/2\rfloor\). We have \(45s<u,\ N\le2^\beta\). The size constraints give \(10D+u\le7v\) and \(12A+4D\le2u+v+3g\). In both cases for the minimum this gives
\[
                      2A+5D+2(\beta+2)<2i .
\]
The square of \((2N+1)z^{4N}az^N\) is at most \(2^{2A+5D+2(\beta+2)}\). Thus even the larger side of the congruence lies below the modulus, which is impossible.

Theorems **hp_weighted** and **hp_integer** give the saving and zero-saving versions. See [scalar tests](check.py), [portable replay](fresh.log) and [original replay](original.log). The general height inequality and Erdős 1052 remain open.
