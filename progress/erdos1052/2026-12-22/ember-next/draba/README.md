# Reduction for shorter samples

For restricted failures with \(u>2g\), consider a residue \(dB\equiv z\bmod 2^t\) with \(0<B<z\le2^p\). Write \(N=\lfloor j/u\rfloor+1,\ J=(2N+1)p\). The **proposed** bound for a [Muscari](../muscari/README.md) saving \(r\) is
\[
   2u^2+u\min(4t,u)+12ur<(3e+u)g+4uJ .
\]

[DrabaCentral](DrabaCentral.lean) proves necessary conditions for a violation. The only residue input needed here is \(\min(t,m)\le A+Np\) from [Begonia](../begonia/README.md). [Cleome](../cleome/README.md) covers \(4t\ge u\), and [Azalea](../azalea/README.md) covers \(t\le J+\nu_2(d-1)\).

Put \(h_0=t-J,\ V=A+C\). For any remaining violation we have \(3Vu+3wg\le u^2+2h_0u+ug\). Because \(N>g\), we have \(J>2g\), so \(2V+J<u\). The two orientations then force \(t<m\). In the far case \(3m+3\le u\), [Reseda](../reseda/README.md) would imply \(A<h_0\), contrary to the residue input. This leaves
\[
             u\le3m+2,\qquad 3V\le u+2h_0,\qquad
             V-m+J\le\min(t,u-2m).
\]
The norm congruence at this precision is the next step. This reduction alone does not prove the proposed bound.

[Scalar checks](check.py) test these implications in both orientations without imposing the full norm relations. See [portable](fresh.log) and [original](original.log) replays.
