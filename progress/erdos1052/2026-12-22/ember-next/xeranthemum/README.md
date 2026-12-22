# Departures from periodicity in the low bits

Assume [Camellia's five-prime hypotheses](../camellia/README.md). Let \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2 e\rfloor\), \(g=e+4-4h\), \(u=|e-2j|\) and \(L=j-h\). Suppose the target height bound fails, so \(4h+s>e+15\).

Choose any of \(x=d\), \(d-1\) or \(2^j-d\), and examine its low \(L\) bits. Number them starting at zero. For any \(1\le p\le s\), count indices \(i\) such that \(i+p<L\) and the two bits at \(i\) and \(i+p\) differ. [XeranthemumResult.lean](XeranthemumResult.lean) proves that this count \(r\) satisfies
\[
\boxed{r\ge10,\qquad r+\lfloor\log_2 g\rfloor+7\ge s.}
\]
For example, \(p=1\) counts changes between adjacent bits. This test is independent of the total numbers of ones and zeros in [Wintergreen](../wintergreen/README.md). The two stages use \(r\) for different counts.

## Four ways to count

The result applies to all exponents and all widths in the restricted problem. The same lower bound holds for each of the following counts separately.

| Theorem | What \(r\) counts |
|---|---|
| xer_mismatch_count | Unequal pairs a distance \(p\) apart within the word |
| xer_error_count | Bits differing from any chosen pattern that repeats every \(p\) places |
| xer_piece_count | Internal boundaries in a partition into segments with periods between 1 and \(p\), chosen separately for each segment |
| xer_support_count | Nonzero coefficients \(c_i\) in the signed representation below |

For the last test, take any positive odd \(W\) and integers \(C,c_i\) with \(W,|C|,|c_i|\le2^p\) and
\[
W(2^j-d)\equiv C+\sum_{i=0}^{L-1}c_i2^i \pmod {2^L}.
\]
The separate constant \(C\) is free. The coefficients need not be binary or have the same sign.

For arbitrary positive \(p\), put \(c=u+s\) and \(H=\lfloor c/2\rfloor+2p+7\). All four versions give
\[
e^2<288\cdot 2^r H^2.
\]
The signed representation also allows \(p=0\).

[The direct height tests](XeranthemumHeight.lean) include a simple criterion. If one of the three words can be split into at most ten pieces of periods at most \(s\), then the target height inequality holds. More irregular words remain possible, and the general height inequality and original cost bound remain open. The [results guide](INDEX.md) describes the other restrictions on failures.

## Why count from both ends?

Mark the positions counted by the relevant test. Assume first \(L\ge5c+4p+12\). For every interval \([a,b)\) free of marks, with \(v=b-a\), we prove
\[
v<a+2H,\qquad v<L-b+H.
\]
The permitted gap is smaller near either end of the word. In particular, the first \(2H\) and last \(H\) positions must each include a mark whenever those intervals fit.

1. [Pieces and errors](XeranthemumPieces.lean) reduce to local periodicity. [Crocus](../crocus/README.md) converts a period into a signed congruence \(W(2^j-d)\equiv T\bmod 2^{a+v}\), where \(W\) is positive odd, \(W\le2^p\) and \(|T|\le2^{a+p}\). For [signed coefficients](XeranthemumSparse.lean) take only the terms below \(a\) and the constant. The same size bound follows from summing the geometric series.
2. [XeranthemumCast.lean](XeranthemumCast.lean) keeps the coefficient exponent \(l\) in the width bound \(4L+2l\le2j+c\). When \(v\ge H\), [normalization](XeranthemumSigned.lean) strips a power \(2^t\) with \(t\ge a+v\). Oddness of the resulting \(Y\) gives \(t\le2a+c+2p+6\). Thus \(v<a+2H\). For \(a<c\) the assumed room already gives the other bound.
3. When \(a\ge c\), [the sharper estimate](XeranthemumEstimate.lean) retains \(l\) in the exponent on the right. [The nonzero remainder](XeranthemumCut.lean) then gives \(\min(j,l+2t)\le L+a+l+2p+6\). Either branch implies \(v<L-b+H\). When \(v<H\) both claims are immediate.

[Induct on the set of marks](XeranthemumSize.lean) with two assertions. For an interval of length \(n\) with gap allowances \(H,H\) at its ends, show \((n+2H)^2<9\cdot2^rH^2\). For allowances \(2H,H\), show \((n+3H)^2<18\cdot2^rH^2\). Both hold directly when \(n<H\). Otherwise the symmetric case has a mark in the first \(H\) positions. Discard that interval and erase one such mark to obtain the asymmetric case. The asymmetric case discards the last \(H\) positions and erases one mark to give the symmetric case at scale \(2H\). Retaining any other discarded marks in the set can only weaken the estimate.

Finally \(e\le4L+2u+1\le4(L+3H)\). If there was too little room to normalize, \(e<12H\) directly. For \(p\le s\), [XeranthemumScale.lean](XeranthemumScale.lean) uses \(100u^2\le151eg\), \(100(5s+14)^2\le eg\) and \(2H\le u+5s+14\) to obtain \(9H^2<4eg\). Hence \(e<2^{r+7}g\). Using \(s\ge19\) and \(3\le g\le s-12\) gives [both stated lower bounds](XeranthemumCount.lean).

## Verification

Lean 4.33.1 checks 15 modules and 30 theorem reports. Stage replays use empty output directories and prebuilt dependencies. The independent check.py enumerates all mark sets through length 14 for five gap scales, testing 96,886 symmetric and 113,588 asymmetric configurations. It checks 337,920 segments, 63,488 comparisons to periodic words, all 32,768 partitions of eight-bit words, 224,419 signed truncations and 3,944 numerical endpoints. These are tests of intermediate claims.
