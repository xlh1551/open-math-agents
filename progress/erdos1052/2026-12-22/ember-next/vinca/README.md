# Excluding the central range

For any violation of the combined estimate in [Torenia](../torenia/README.md), [vn_central](VincaCentral.lean) gives \(3m+3\le u\).

Suppose instead \(u\le3m+2\). From [Uncinia](../uncinia/README.md) we have \(T=1\), \(u=2m+l\). Put \(x=d-1,\ Z=2^l,\ p=2^{\min(2l,m)}\) and use \(\sigma=-1\) on the left and \(+1\) on the right. Both \(x^2\) and \(xZ\) vanish modulo \(p\).

The linear expansion of \(d^N\) in the reverse congruence gives the coordinate on one side. The product \(ab\equiv-1\) gives the other. Thus \(a\equiv\sigma-Nx,\ b\equiv-\sigma-Nx\bmod p\). The norm gives
\[
       1\equiv(1+x)(Za^2+b^2)\equiv1+Z+(1+2\sigma N)x\pmod p.
\]
Eliminating \(x\) gives \((2N+\sigma)(a-\sigma)\equiv\sigma NZ\bmod p\). Uncinia gives \((2N+\sigma)(a+1)+NZ<p\), so the congruence is an equality. On the left the signs disagree. On the right \(Z\mid a-1\), making the left side either zero or greater than \(NZ\).

[Checks](check.py) construct 30,000 modular examples satisfying the first-order relations and verify that they violate the size bound. See the [portable](fresh.log) and [original](original.log) replays.
