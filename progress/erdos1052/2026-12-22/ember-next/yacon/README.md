# What must appear near a nonzero signed coefficient

Use the [signed expansion](../wallwort/README.md) with \(s=\lfloor\log_2 e\rfloor,\ u=|e-2j|,\ R=u+3s+2p+8\) and \(L=j-h\). Assume a restricted height failure and the length condition `XerRoom`. [The support theorem](YaconSupport.lean) provides a subset \(S\) of the original nonzero positions. It still has a position between \(2T\) inclusive and \(6T\) exclusive whenever \(T\ge 4R,\ 6T\le L\). It also satisfies the following local constraint.

For **every** \(H\in S\) and \(T\ge 4R\) with \(3T\le H,\ H+3T\le L\), the interval
\[
                   [H+T,H+3T)
\]
contains a member of \(S\) or a sum of two members strictly below \(H\), allowing repetition.

## Proof

Suppose both alternatives fail. [Split](YaconPrefix.lean) the expansion at \(H\) and \(H+T\), calling the sums below and between the cuts \(A,B\) respectively. Higher terms vanish modulo \(2^{H+3T}\). Since \(H\) occurs and the support is minimal, \(B\ne0\). Write
\[
    F(x)=2^\ell(C+x)^2+WQ(C+x)+W^2Y.
\]
The [local polynomial congruence](YaconSupport.lean) gives \(F(A+B)\equiv0\). In \(F(A)\), no term has position in the forbidden interval. Keeping just the lower terms gives [a small integer](YaconPrefix.lean) \(N\) with \(|N|\le2^{H+T+R}\) and \(F(A)\equiv N\). For the upper terms use divisibility. The count and size bounds from [Ximenia](../ximenia/README.md) control the lower terms even when several have the same position.

Since \(2^H\mid B\) and \(H\ge3T\), the term in \(B^2\) vanishes. Substitute \(WD\equiv C+A+B\) in the [difference of the two polynomial values](YaconIdentity.lean) to obtain
\[
               Z\eta\equiv -N\pmod{2^{H+3T}},\quad
               Z=BW,\quad \eta=2^{\ell+1}D+Q .
\]
Put \(\Delta=Q^2-4\cdot2^\ell Y\). Then \(\eta^2=\Delta+2^{j+\ell+2}Q\) and \(|\Delta|\le2^{R+3}\). Here \(Z\ne0,\ 2^H\mid Z\) and \(|Z|\le 2^{H+T+R}\).

[Squaring](YaconSquare.lean) gives \(N^2=Z^2\Delta\) exactly. The difference is divisible by \(2^{2H+3T}\) and is strictly smaller in magnitude. Finally
\[
      (Z\eta-N)(Z\eta+N)=Z^2\,2^{j+\ell+2}Q.
\]
Write \(v=\nu_2(Z)\). As \(\eta\) and \(Q\) are odd and \(v+1<H+3T\), the first factor has order \(v+1\), since it agrees with \(2Z\eta\) to the required precision. The [second factor](YaconOrder.lean) is nonzero with order \(v+j+\ell+1\). Its magnitude is too small by \(v\ge H,\ D\le 2^{L+2},\ 4L\le 2j+u+s\) and \(6T\le L\).

[Independent tests](check.py) check 10,000 integer substitutions and 80,000 ordered pairs. They exercise the identities without assuming any examples of height failure. See [portable](fresh.log) and [original](original.log) replays.
