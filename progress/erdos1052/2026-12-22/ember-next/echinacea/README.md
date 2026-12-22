# Two ends and longer periods

Suppose the restricted height inequality fails. Put \(s=\lfloor\log_2 e\rfloor,\ t=\lfloor\log_2 s\rfloor,\ g=e+4-4h\) and \(A=\lfloor\sqrt{(\lfloor t/2\rfloor+3)r}\rfloor\).

[The support result](EchinaceaLower.lean) applies to an odd positive multiplier \(W\le2^p\) and signed expansion
\[
 W(2^j-d)\equiv C+\sum_{i<L}2^if_i\pmod{2^L},\qquad L=j-h,\quad |f_i|,|C|\le2^p.
\]
Count \(r\) nonzero coefficients, excluding \(C\). Then

* If \(p\le s\), we have \(s\le13+\lfloor\log_2 g\rfloor+4A\).
* If \(p^2\le2^ve\) for a natural number \(v\), we have \(s\le15+v+\lfloor\log_2 g\rfloor+4A\).
* If \(p^2\le e\) and \(s\ge128\), we have \(s^2\le20tr\).

[For binary words](EchinaceaWords.lean) take any positive shift \(p\). All three results apply with \(r\) the number of mismatches at distance \(p\) among the low \(L\) bits of \(2^j-d,\ d-1\) or \(d\). In particular \(p=1\) counts changes. The coefficient 20 improves the [one-ended](../acanthus/README.md) coefficient 40, and the final inequality reaches every shift up to \(\sqrt e\).

## Proof

[The size estimate](EchinaceaSize.lean) uses \(R=R_0+2p\), where \(R_0\) is the span at zero budget. This gives \(9R^2<16e(2^{v+2}g)\) for the second bound. [Apply the count](EchinaceaCount.lean) assuming the claimed logarithmic inequality fails. If \(14R4^A\le L\), the support contains a mark, giving \(A>0\). At scale \(A-1\) the [two-ended count](../datura/README.md) then contradicts the floor in the definition of \(A\). Hence \(L<14R4^A\), and the size estimate gives the claimed logarithmic inequality. For the last bound use \(v=0\) and \(g\le s-12\), separating \(t=7\) where the rounding matters.

See [integer checks](check.py), [portable replay](fresh.log) and [original replay](original.log). These are necessary restrictions on failures. They leave general irregular words possible.
