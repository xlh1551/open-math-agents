# The second leading scale

Assume the [first-scale data](../nicotiana/README.md) with
\(N=2^n,\ K=2^k,\ Q=2^b,\ 2NQ=K^2,\ T+x=N/2+F,\ 0<F<Q\).
Define \(y=K-x,\ E=Q-F\), take \(\ell\) to be the bit length of \(y\), and put \(J=2^\ell,\ a=k-\ell\).

[OstaraPower](OstaraPower.lean) shows \(y\) odd with \(3\le y\le K/16\). If \(y=1\), then \(K\equiv1\bmod15\), impossible for odd \(k\). The cut at \(\ell-1\) of \(x\) is the even number \(2^{a+1}-2\). It must be divisible by 15, so \(a\ge4\) and \(4\mid a\).

[OstaraData](OstaraData.lean) and [OstaraScale](OstaraScale.lean) give
\[
       4Qy(K+x)<4K^2E<4Qy(K+x)+5K^2 .
\]
Also \(T+E\equiv10\bmod15\), since \(15\mid x\) and \(N/2=2^{2r}Q\), with \(r\equiv1\bmod4,\ b\) odd. If \(1\le E\le5\), the only allowed residue of \(T\) would be 7 when \(E=3\), but then \(T\) is even. Thus \(E\ge6\). If \(b\le a+1\), the displayed inequalities give \(4E<21\). Parity now forces \(b\ge a+3\).

## The scale cannot be too narrow

[OstaraStrip](OstaraStrip.lean) writes \(T=KC+y+F\). We have \(64Q\le K\), and the error estimate gives \(E<y\). If \(J<4Q\), the two exponent phases imply \(4J\le Q\), so \(Q<y+F<5Q/4\). Thus \(\lfloor T/2^{b-1}\rfloor\equiv2\bmod8\), forbidden by the [prefix table](../lilac/README.md). Therefore \(J\ge4Q\).

If \(y+F<J\), the cut of \(T\) at \(\ell\) is even and hence divisible by 15. Four bits lower, its high part contributes a multiple of 240 and the leading four bits of \(y+F\) must be 15. This gives \(16(y+F)\ge15J\), which also holds when \(y+F\ge J\). Since \(F<Q\), [OstaraLead](OstaraLead.lean) concludes \(16y>11J\).

## Verification

[Arithmetic tests](check.py) check 2,904 second-scale cases, including 1,301 at the excluded narrow scale. These synthetic examples need only the local inequalities for the comparison being tested. Lean 4.33.1 used prebuilt [portable](fresh.log) and [original](original.log) dependencies.
