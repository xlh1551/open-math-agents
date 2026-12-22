# Comparing the leading squares after deleting a group of terms

Use the [quadratic identity](../wallwort/README.md)
\[
  2^\ell D^2+qD+C=2^jq,\quad 2^L\le D\le2^{L+2},
  \qquad 4L\le2j+c.
\]
Here \(q\) is odd, nonnegative, \(q^2,|2^\ell C|\le2^c,\ \ell\le c\). Write \(F(X)=2^\ell X^2+WqX+W^2C\). Let \(a+H+T=L,\ K=a+L,\ H\ge3T,\ a\ge2T,\ T\ge4R,\ R\ge c+2s+2p+8\).

[The obstruction](BalsamTaylor.lean) concerns a nonzero multiple \(B\) of \(2^a\) with \(|B|\le2^{a+T+s+1+p}\), and \(1\le W\le2^p\). The value \(F(WD-B)\) cannot agree modulo \(2^K\) with any \(N\) of magnitude at most \(2^{K-2T+R+1}\).

## Proof

Put \(Z=BW,\ Y=Z(2^{\ell+1}D+q)\). If such an \(N\) existed then \(M=2^jW^2q-F(WD-B)+N\) would be a multiple of \(2^K\). The identity \(Y-M=2^\ell B^2-N\) gives \(|Y-M|\le2^{K-2T+R+2}\), while \(2^K\le|Y|\le2^{K+T+R}\).

The [discriminant calculation](BalsamRoot.lean) gives \(Y^2=Z^2(\Delta+2^{j+\ell+2}q)\) for the odd integer \(\Delta=q^2-4\cdot2^\ell C\). The difference \(Y^2-M^2-Z^2\Delta\) is divisible by \(2^{2K-c}\), using \(2^a\mid Z\). Its magnitude is strictly smaller. Thus \(Y^2-M^2=Z^2\Delta\ne0\). But the latter has magnitude below \(2^{a+K}\), contradicting [the spacing of these squares](BalsamGap.lean). Indeed \(2^a\mid Y-M\) and \(|Y+M|\ge|Y|\).

[Arithmetic tests](check.py) cover 20,250 exact substitutions and 75,520 square comparisons. See [portable](fresh.log) and [original](original.log) replays. Applying this result to a gap in the reflected support requires separate work.
