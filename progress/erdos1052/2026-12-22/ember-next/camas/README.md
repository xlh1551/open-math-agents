# Splitting the word for the upper end

Use [the preceding notation](../balsam/README.md) and the same reduced signed support \(S\) as in [Yacon](../yacon/README.md). Write \(W D\equiv C+\sum_{i\in S}2^if_i\pmod{2^L}\). Denote the constant in the original polynomial by \(C_0\), so that \(F(X)=2^\ell X^2+WqX+W^2C_0\). Put \(a+H+T=L,\ K=a+L\).

[The deletion theorem](CamasDelete.lean) rules out the following conditions together, assuming the scale and coefficient hypotheses.

* There is a mark at \(a+T\).
* Every mark up to \(a\) is at most \(a-2T\).
* For marks \(i,j>a+T\), either \(i+j\le K-2T\) or \(i+j\ge K\).

## Proof

[Split the sum](CamasSplit.lean) into \(U\) from the constant and positions up to \(a\), \(B\) from \((a,a+T]\) and \(V\) from positions above \(a+T\). The first condition and minimality ensure \(B\ne0\). Put \(X=WD-B\). Then \(2^L\) divides \(X-U-V\) and \(2^a\) divides \(X-U+V\). Multiplying gives
\[
                (X-U)^2\equiv V^2\pmod{2^K}.
\]
This also handles a signed expansion given only modulo \(2^L\).

[Collect the terms](CamasPairs.lean) of \(V^2\) below \(K\) into \(N\). By the third condition their positions are at most \(K-2T\). The remaining terms are divisible by \(2^K\). Thus
\[
 F(X)\equiv 2^\ell N+2^\ell U(2X-U)+WqX+W^2 C_0\pmod{2^K}.
\]
[The bounds](CamasApprox.lean) on \(U,B,N\) put the magnitude of this residue at most \(2^{K-2T+R+1}\), which Balsam excludes.

[Arithmetic tests](check.py) check 16,000 decompositions, including 519 with both gap conditions. See [portable](fresh.log) and [original](original.log) replays.
