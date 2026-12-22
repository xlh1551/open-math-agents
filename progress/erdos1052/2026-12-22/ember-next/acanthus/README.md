# Changes between bits at a fixed distance

Suppose the [restricted height estimate](INDEX.md) fails. Let \(s=\lfloor\log_2 e\rfloor,\ g=e+4-4h,\ L=j-h,\ D=2^j-d\). For any of \(x=D,d-1,d\) and any \(1\le p\le s\), count
\[
 r=\#\{0\le i<L-p:\mathrm{bit}_i(x)\ne\mathrm{bit}_{i+p}(x)\}.
\]
Bit zero is the units bit. Write \(t=\lfloor\log_2s\rfloor,\ J=\lfloor t/2\rfloor+1\). The [applied theorem](AcanthusWords.lean) gives
\[
 s\le11+\lfloor\log_2g\rfloor+4\lfloor\sqrt{2(J+2)r}\rfloor,\qquad
 s\ge128\ \Longrightarrow\ s^2\le40t r .
\]
For \(p=1\), the count is exactly the number of adjacent changes in the low \(L\) bits. This bound allows words with many changes. The general height estimate remains open.

## Signed representation

With \(W=2^p-1\), [telescoping the digits](AcanthusBits.lean) and [subtracting the shifted sum](AcanthusShift.lean) give
\[
 Wx\equiv -(x\bmod 2^p)+
 \sum_{0\le i<L-p} 2^{p+i}\bigl(\mathrm{bit}_i(x)-\mathrm{bit}_{i+p}(x)\bigr)\pmod{2^L}.
\]
Thus the nonzero positions are exactly the mismatch indices moved up by \(p\). For \(x=d\) or \(d-1\) use \(D+x+u=2^j\) with \(u=0\) or \(1\) respectively. Negate the coefficients and change the constant to \((x\bmod2^p)-Wu\). In every case the budget is \(p\), so [Abelia](../abelia/README.md) applies.

[Independent tests](check.py) cover all 2,046 binary words of lengths one through ten with leading zeros allowed, 18,434 direct expansions and 36,868 complement identities. See [portable](fresh.log) and [original](original.log) replays.
