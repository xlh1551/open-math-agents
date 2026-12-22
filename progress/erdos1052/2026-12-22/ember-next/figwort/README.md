# One signed term for each internal boundary

Suppose the low \(L\) bits of \(x\) are split into consecutive periodic segments with \(m\) internal boundaries. Choose a positive odd \(W\) divisible by \(2^q-1\) for each segment period \(q\). Then
\[
 W x\equiv -A+\sum_{i<L}2^i f_i\pmod{2^L},\qquad
 0\le A\le W,\quad |f_i|\le W,\quad \#\{i<L:f_i\ne0\}\le m.
\]

* [Block identity](FigwortBlock.lean). For a segment of length \(v\) with value \(B\), use the lowest \(q\) bits at its start to get \(0\le A_0\le Q=2^q-1\). The [period lemma](../crocus/CrocusPeriod.lean) gives \(2^v\mid QB+A_0\). Because \(B\le2^v-1\), the quotient is in \([0,Q]\). This includes \(v<q\) even when the initial bits extend beyond the segment. Multiplying by \(W/Q\) gives \(WB+A=2^v F\) with \(A,F\in[0,W]\).
* [Partition](FigwortChain.lean). A common multiple suffices. For a bound \(p\) on each period, use the product over segments, at most \(2^{(m+1)p}\). Arbitrary supplied cuts outside the low word can be dropped.
* [Append](FigwortAppend.lean) and [sum](FigwortSum.lean). At an internal boundary, the previous \(F\) and the next \(A\) contribute \(F-A\). The absolute value is at most \(W\). The final \(F\) disappears modulo \(2^L\).
* [Application](FigwortWords.lean). For \(x=2^j-d,d-1,d\), with \(L=j-h\), the signed representation of \(W(2^j-d)\) follows by an optional sign change and an adjustment of the initial constant. Thus [Echinacea](../echinacea/README.md) applies to some support of size at most \(m\) whenever the restricted height inequality fails.

[Tests](check.py) cover 32,507 blocks, including 7,438 shorter than their period. All 5,000 partitions were checked with both a product and a least common multiple. See [portable](fresh.log) and [original](original.log) replays.
