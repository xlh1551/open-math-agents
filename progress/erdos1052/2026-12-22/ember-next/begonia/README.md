# Width bound from a short positive residue

Keep the [Azalea](../azalea/README.md) restricted failure and assume \(u>2g\). Let \(0<B<z\le 2^p\) and \(dB\equiv z\bmod 2^t\). If \(4t\ge u\), then for any [Muscari](../muscari/README.md) saving \(r\),
\[
                   u^2+4ur<e(g+p)+u\max(g,p).
\]
[The proof](BegoniaResidue.lean) includes the integer specialization \(B=1,\ r=0\). For example, a residue \(z=9\) permits \(p=4\). At \(g=13\) the integer bound reads \(u^2<17e+13u\). The theorem assumes the stated residue length. It does not force such a residue to occur.

## The two comparisons

Take the state in [Reseda](../reseda/README.md), writing \(V=A+C=Ng-2r\), \(N=\lfloor j/u\rfloor+1\), \(w=j\bmod u,\ m=\min(w,u-w)\), \(i=\min(t,m)\). Use \(\sigma=-1\) on the left (\(w=m\)) and \(+1\) on the right (\(w=u-m\)).

The reverse congruence shows that \(2^i\) divides \(aB^N+z^N\) on the left. On the right, use \(ab\equiv-1\bmod 2^m\) to see that \(2^i\) divides \(az^N-B^N\). Each quantity is positive and at most \(2^{A+Np}\), hence \(i\le A+Np\). No cancellation of \(B\) is needed.

If \(m\le t\), the exponent formula \(4A+u=2m+2V+\sigma g\) and \(A\ge1\) give \(u+2\le2V+\sigma g+2Np\). If \(m>t\), then \(m<V\) gives \(2u\le u+4t<4V+\sigma g+4Np\). Multiply by \(u\) in each case and substitute \(2Nu=e+\sigma(2m-u)\). The correction to \(e(g+p)\) after division by the common factor is at most \(u\max(g,p)\).

[Arithmetic checks](check.py) test both residue identities and all four size comparisons. See [portable](fresh.log) and [original](original.log) replays.
