# A first-order identity from the norm

Under a hypothetical integer violation in [Fritillaria](../fritillaria/README.md), put \(v=u-2m,\ Z=2^v,\ L=2N+1,\ y=az^N\). Let \(D=\min((2N+1)p,A+C-m)\). [GypsophilaIdentity](GypsophilaIdentity.lean) gives \(z^{2N}<2^D\), hence \(y^2<2^{2A+D}\). The product identity gives \(y\equiv1\bmod 2^{\min(m,v)}\) with \(y>1\). Comparing sizes forces \(4v<u\), so \(m>v\) and \(Z\mid y-1\).

Use the modulus \(M=2^{\min(m,2v)}\). The norm and \(ad^N\equiv1\bmod M\) give
\[
              z^L a^2\equiv d(1+Za^4)\pmod M.
\]
Raise to the power \(N\), then multiply by \(a\). This gives \(y^L\equiv1+NZa^4\bmod M\) because \(M\mid Z^2\). Expand \(y^L\) about 1 and multiply by \(z^{4N}\). Since \(Z y^4\equiv Z\bmod M\), the result is
\[
                  L z^{4N}(y-1)\equiv NZ\pmod M.
\]
The left side exceeds \(NZ\) because \(y-1\) is a positive multiple of \(Z\). It remains to show it is smaller than \(M\).

[Arithmetic tests](check.py) construct compatible congruences without the size bound. The [portable](fresh.log) and [original](original.log) replays check the Lean argument.
