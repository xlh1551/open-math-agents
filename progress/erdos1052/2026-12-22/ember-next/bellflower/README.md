# An individual test for lower widths

Assume [the restricted five-prime hypotheses](../camellia/README.md). Write \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2e\rfloor\), \(u=e-2j\) and \(g=e+4-4h\). A failure is \(4h+s>e+15\). No primality assumption on \(e\) is needed.

## Signed residues

Suppose \(0<u\le s\). For **every integer** \(R\equiv 2^{\lfloor e/2\rfloor}\pmod e\), [bell_bound](BellflowerBound.lean) proves that a failure requires
\[
 \boxed{2^u<648R^2,\qquad 2^{u+g}<2^{23}R^4.}
\]
Thus for \(|R|\le2^L\), [bell_log and bell_height](BellflowerHeight.lean) give an explicit test. The desired height bound holds if either \(u>2L+9\) or \(u+g>4L+22\).

For example \(e=10{,}369\cdot54{,}547=565{,}597{,}843\) gives \(R=-343\). At \(j=282{,}798{,}907\), \(u=s=29\). Taking \(L=9\) would require \(u\le27\), so the height inequality follows under the standing assumptions. [Python](check.py) checks the values in this example. Lean proves the general theorem. There is no claim of a witness at this exponent.

[Freesia](../freesia/README.md) excludes every failure with \(e\le2j+s\) for \(|R|\le180\). The new estimate also applies to larger residues. For \(e<2j\) see [Elder](../elder/README.md). Other widths and large residues remain open. See the [results guide](INDEX.md).

## Why an exact square is impossible

For any lower failure \(u>0\), [Sweetpea](../sweetpea/SweetpeaData.lean) gives \(B=2^u\), \(D=2^j-d\), \(2m=u+g\) and
\[
 BD^2+1=dq,\qquad 2^{m-2}<q<2^m.
\]
[bell_square](BellflowerSquare.lean) proves that **if \(j\) is even, \(q\ne 1+2T^2\) for every natural \(T\)**. This assertion has no upper bound on \(u\).

Suppose equality holds. Then \(m=2k+1\) is odd. Set \(U=2^k\), \(i=h-u-2\), \(Z=2^i\). [The scale estimates](BellflowerScale.lean) give even \(i\), \(j=u+2i+2k+3\) and \(qD+1<BZ^2\). The strict quotient bounds imply \(U\le2T\) and \(T<U\), so
\[
 (4UT+1)^2+1\le (4UT)^2+8U^2 < (4UT+2)^2 .
\]
Now \(BD^2+(qD+1)=2^jq=BZ^2((4UT)^2+8U^2)\). [Comparing squares](BellflowerCompare.lean) yields
\[
 (4UT+1)Z<D<(4UT+2)Z .
\]
The resulting [prefix](BellflowerPrefix.lean) satisfies
\[
 P=\lfloor(d-1)/Z\rfloor,\qquad P+2+4UT=2^{j-i}.
\]
In particular \(P\) is even. The allowed binary structure of \(d-1\) passes to any even prefix, so \(15\mid P\). Also \(d\equiv1\pmod3\) and \(j\) is even, hence \(3\mid D\) and \(q\equiv1\pmod3\). The assumed square form forces \(3\mid T\). Since \(j-i\) is even, the prefix equation gives \(P\equiv2\pmod3\), a contradiction.

[bell_middle](BellflowerMiddle.lean) excludes the same square form for **either parity** if \(3B+4\le4q\) and \(8q\le9B\). In this band the quotient bounds force \(u\le m\le u+2\). Odd \(j\) leaves only \(m=u+1\), where [Lantana's forbidden interval](../lantana/LantanaBand.lean) gives the contradiction.

## From the square to the signed test

For \(0<u=2v+1\le s\), put \(Y=2^v\), \(Q=1+2(Y-R)^2\). [The residue calculation](BellflowerResidue.lean) gives \(q\equiv Q\pmod e\), \(q<e\), and \(q,e\) odd. Thus \(q\le Q\). Freesia excludes \(R=0\).

If \(Y\ge18|R|\), then \(3B+4\le4Q\), \(8Q\le9B\). As \(B\le e\), this gives \(Q<2e\). The only possible values are \(q\) and \(q+e\), and parity excludes the latter. Equality contradicts the middle band obstruction with \(T=|Y-R|\).

Hence \(Y<18|R|\). [The remaining estimates](BellflowerEstimate.lean) are
\[
 B=2Y^2<648R^2,\qquad q\le Q<723R^2,\qquad
 2^{u+g}<16q^2<2^{23}R^4.
\]

## Verification

Lean 4.33.1 checks 10 modules and 23 theorem reports using prebuilt dependencies. For the portable chain extract the complete Xeranthemum base and the archive of additions together, then run `bash ember-next/bellflower/verify-all.sh` with the [pinned dependencies](../camellia/README.md).

[check.py](check.py) tests 4,095 square comparisons, 32,760 synthetic prefixes and 267,122 signed estimates. The synthetic prefixes test only the interval calculation.
