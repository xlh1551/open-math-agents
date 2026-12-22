# Precision for the right unit

Under the same putative violation as [Watsonia](../watsonia/README.md), write \(\beta=\lfloor s/2\rfloor,\ H=2^m,\ P=2^{m-\beta},\ L=2N+1\).

[XylopiaPrecision](XylopiaPrecision.lean) gives
\[
   N\le 2^\beta,\qquad m\ge7\beta+13,\qquad
   P\mid d-1,\quad P\mid H,\quad
   d^N+HT\equiv1,\quad T\equiv d^L\pmod{P^4}.
\]

On the right \(4N\le2V<u\), and \(2Nu<e\). Hence \(8N^2<e<2^{s+1}\). The inequalities \(45s<u<10m\) give the lower bound on \(m\). Also \(4(m-\beta)\le u-2m\) by \(6m<u+g\) and \(g\le s-12\).

The reverse congruence gives \(d^N\equiv1\bmod H\). Square it to obtain \(d^{2N}\equiv1\bmod 2H\). The valuation formula for the even exponent \(2N\) gives \(P\mid d-1\), since \(d\equiv1\bmod 8\). Finally \(b\equiv-d^N\bmod P^4\), and the norm gives \(T\equiv db^2\) at that precision.

[Independent checks](check.py) construct 640 solutions of both modular conditions, including even \(N\). They do not impose the upper bound on \(T\). See [portable](fresh.log) and [original](original.log) replays.
