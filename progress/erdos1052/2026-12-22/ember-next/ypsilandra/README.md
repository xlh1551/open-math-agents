# A cubic identity for the terminal congruences

Let \(p\mid x,H\), \(n,L\in\mathbb N\) and take
\[
 (1+x)^n+HT\equiv1,\qquad T\equiv(1+x)^L\pmod {p^4}.
\]
Define
\[
 C=6n^3(T-1)+6n^2LH+L(4L-n)(4L-2n)H^3-3nL(3L-n)H^2.
\]
[The reduction](YpsilandraPower.lean) gives **\(12C\equiv0\bmod p^4\)**. The factor 12 stays in the assertion, so no coprimality condition on the modulus or exponents is needed.

For \(F_i=6+6ix+3i(i-1)x^2+i(i-1)(i-2)x^3\), induction gives \(6(1+x)^i\equiv F_i\bmod p^4\). Both \(E=6T-F_L\) and \(D=F_n-6+HF_L\) are divisible by \(p^4\). Substitute \(x=pX,\ H=pY\). The identity in `yp_ident` is
\[
                        12C=12n^3E+RD-p^4W,
\]
where the source displays the degree-two multiplier \(R\) in \(p\) and the integer polynomial \(W\). The next step is to bound \(12C\) using [Xylopia](../xylopia/README.md).

[Arithmetic checks](check.py) include 20,000 integer identities and 20,000 modular examples. See the [portable](fresh.log) and [original](original.log) replays.
