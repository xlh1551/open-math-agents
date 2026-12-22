# From a binary run to quotient distance

Put \(X=2^{j-h}\), \(D=2^j-d\), \(W=2^w\). For \(R=2^a\) and \(A=2R-1\), consider \(a\) extra zeros after the mandatory zero and the following \(b\) ones. The proofs use only
\[
          AX\le RD,\qquad 2^b(RD-AX)\le X .
\]
These allow any shorter run of ones as well.

## A strict width constraint

[The balance equation](UrenaData.lean) is \(Pq=MD^2+E\), with \(P=2^j\), \(MX^2=PW\) and \(0<2^{w+6}E<P\). In particular \(R^2q>A^2W\). [UrenaTop](UrenaTop.lean) proves \(R(4W-q)<4W\). The square gap \((4W-q)^2>4W\) forces \(2a<w+2\). Thus the center \(A^2W/R^2\) is integral or a half-integer.

## Controlling roundoff

Choose \(C=1\) or \(2\) so that \(U=CA^2W/R^2\) is integral. Put \(z=Cq-U>0\). [UrenaRun](UrenaRun.lean) gives
\[
                         2^{a+b}z\le4CW.
\]
Indeed, if \(2(RD+AX)\le sRX\) with \(s\le8\), then \(2\cdot2^b((RD)^2-(AX)^2)\le sRX^2\). The [integer comparison](UrenaTransfer.lean) gives \(2\cdot2^{a+b}z\le sCW\) whenever \(a+b\le w+4\). This follows by bounding \(2C\,2^{a+b}E<P\), then using integrality. If \(a+b>w+4\), shorten the run to \(w+4-a\). The resulting inequality contradicts \(z\ge1\). This proves the comparison without assuming an upper bound on \(b\).

[Exact tests](check.py) construct 212,588 ordinary comparisons and 149 doubled ones via integer square roots. The [portable](fresh.log) and [original](original.log) replays check the general statements in Lean 4.33.1.
