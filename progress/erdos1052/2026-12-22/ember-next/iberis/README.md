# Counting exceptional exponents near the width limit

Let \(P\) count distinct exponents \(e\le N\) admitting a restricted height failure with
\[
 \Delta=(3e+2u)g-2u^2\le Bu,\qquad u=|e-2j|,\quad g=e+4-4h.
\]
For \(t=\lfloor\log_2 N\rfloor,\ M=\lfloor\sqrt{2Nt}\rfloor\) we have
\[
                   P\le4B+8B^2tM.
\]
In particular, if \(N\ge2,\ B^6\le N\), then \(P^6\le2^{27}t^9N^5\). The exponent \(5/6\) gives a power saving in this part of the width range. Both prime and composite exponents are included. The count leaves interior widths unresolved.

## Encoding

By [Hellebore](../hellebore/README.md), \(ug<\Delta\), \(1\le u\le M\) and \(3\le g\le t\). If \(u\le2g\), then \(g<B\) and \(3eg\le Bu+2u^2<10Bg\), hence \(e<4B\).

Otherwise there is a \(k\) with \(u|3e-ku|<2\Delta\). [The two auxiliary coordinates](IberisCode.lean) are
\[
                 a=(k+2)g-2u,\qquad b=3e+2B-ku.
\]
Here \(0<a<2B\) since \(au=\Delta+(ku-3e)g\) and \(|ku-3e|g<\Delta\). Likewise \(0<b<4B\).

[The decoder](IberisBox.lean) recovers \(k=(a+2u)/g-2\) and then \(e=(ku+b-2B)/3\). The number of possible \((u,g,a,b)\) gives the [finite bound](IberisCount.lean). The [power estimate](IberisPower.lean) uses \(M^2\le2Nt\) and \(B^{12}\le N^2\).

[Independent checks](check.py) exercise 560 small cases, 27,324 decodings and 800 endpoints for the power estimate. See [portable](fresh.log) and [original](original.log) replays.
