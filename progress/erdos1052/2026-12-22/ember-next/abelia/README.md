# A lower bound for signed support

Assume the [signed expansion](../wallwort/README.md) for a restricted height failure with coefficient budget \(p\le s=\lfloor\log_2 e\rfloor\). Let \(r\) be the number of nonzero coefficients, \(g=e+4-4h,\ t=\lfloor\log_2 s\rfloor,\ J=\lfloor t/2\rfloor+1\). The [result](AbeliaLog.lean) is
\[
 s\le 11+\lfloor\log_2g\rfloor+4\lfloor\sqrt{2(J+2)r}\rfloor .
\]
For \(s\ge128\) this implies \(s^2\le40t r\). The square-root statement is usually stronger. The older [linear bound](../xeranthemum/README.md) can still win for moderate \(s\).

## Proof

Write \(A=\lfloor\sqrt{2(J+2)r}\rfloor,\ R=|e-2j|+3s+2p+8\) and \(L=j-h\). The earlier linear bound gives \(r\ge10\), hence \(A\ge1\). If the displayed bound fails, then \(11+4A<s\), so the [slot estimate](AbeliaSlots.lean) supplies \(4^J\ge7\lceil(A+1)/2\rceil\).

If \(7R\cdot4^A\le L\), apply [Zantedeschia](../zantedeschia/README.md) at \(k=A-1\) to get \((A+1)^2\le 2(J+2)r\), impossible. Thus \(L<7R\cdot4^A\). The [size estimates](AbeliaSize.lean) give \(4e\le17L,\ 9R^2<16eg\), so \(9e<17^2\cdot7^2g\,2^{4A}\). Since \(17^2\cdot7^2<9\cdot2^{11}\), taking integer logarithms contradicts the initial assumption.

Finally \(g\le s-12\). When \(s\ge128\), we have \(8(J+2)\le7t,\ 32(13+t)\le5s\), whence \(27s\le128A\). Square and substitute the bound for \(J\).

[Integer tests](check.py) cover 32,685 rounding cases through \(s=8192\). See [portable](fresh.log) and [original](original.log) replays. This constrains a failure's binary structure. It leaves the central height inequality open.
