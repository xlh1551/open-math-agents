# Width slack and the quotient

Use the notation of [Muscari](../muscari/README.md), including \(u>2g\). Set
\[
            E=(3e+u)g-2u^2+12u,\qquad K=2^k.
\]
[The two lower bounds](NigellaData.lean) are
\[
                5e<(2^g-1)E,\qquad 5e(K-q)<KE .
\]
The second inequality forces \(q/K\) towards one as \(E/e\) decreases. The first holds independently of the position of \(q\) in its band.

For \(D=2^j-d,\ X=2^{j-h}\) with \(2D<3X\) one gets
\[
 2u^2+9e<(3e+u)g+51u.
\]
If \(k\ge9\) in that branch one also gets
\[
 10u^2+54e<5(3e+u)g+318u .
\]

## Proof

[Integer powers](NigellaPowers.lean) give \((Q+i)Q^i\le Q(Q+1)^i\) by induction. At \(i=Q>0\) this gives \(2Q^Q\le(Q+1)^Q\). More generally, from \(2^aQ^b\le P^b,\ b>0\), take the \(b\)-th power on both sides of
\(2^{\lfloor am/b\rfloor}Q^m\le P^m\) to verify the rounded estimate.

[Use \(m=\lfloor j/u\rfloor-1\)](NigellaSlack.lean) and \(Q=2^g-1\) or \(Q=\lfloor(K-1)/(K-q)\rfloor\). For the latter, \((Q+1)q\le QK\), and \(Q(K-q)<K\). In both cases Muscari gives \(12u(\lfloor m/Q\rfloor+1)<E\). Now \(6e<12um+30u\) and \(223u<e\) prove the assertions.

[For the lower branch](NigellaRatio.lean), Lantana gives \(16D<17X\) and \(1024q<289K+1024\). Thus \(3q\le K\) for \(k\ge5\), and \(7q\le2K\) for \(k\ge9\). The savings use \(2^3\le3^2\) and \(2^9 2^5\le7^5\).

[Arithmetic tests](check.py) checked 53,200 power comparisons and 20,000 rounding and lower branch examples. See [portable](fresh.log) and [original](original.log) replays.
