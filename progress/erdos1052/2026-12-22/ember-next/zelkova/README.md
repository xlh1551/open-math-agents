# A count independent of the step

Take \(e=E+Di\) with \(E\ge0,\ D>0,\ 0\le i<2^w\). Under [Camellia's restricted hypotheses](../camellia/README.md), write
\[
 j=\operatorname{bayWidth}(d),\quad h=\operatorname{bayHeight}(d),
 \quad s=\lfloor\log_2e\rfloor,\quad r=e-2j-s,\quad g=e+4-4h.
\]
For any integer \(A\ge0\), let \(P\) count the positions with \(e\) prime and at least one restricted failure satisfying
\[
 e+15<4h+s,\qquad r\le A,\qquad 3r+g\le s+2A.
\]
See [ZelkBad](ZelkovaPrime.lean) and [zelkSlice](ZelkovaRecord.lean). A prime failure has \(r\ge3\), so natural subtraction agrees with this definition of \(r\).

Set \(K=w+A+4\). If \(T\ge1\) bounds the number of positive divisors of every \(1\le M<2^{w+2A+2}\), then [zelk_count](ZelkovaCount.lean) proves
\[
 33^K P\le 2^{52}(w+1)(A+1)T\,40^K .
\]
The right side has no dependence on the size or factorization of \(D\). The general height inequality remains open. See the [results guide](INDEX.md).

## Why three positions suffice

Let \(a=v_2(D)\). If \(a>A\), [Ylang's estimate](../ylang/YlangCount.lean) already gives the bound. Otherwise put position zero aside. For each other position, [record](ZelkovaRecord.lean) the dyadic scale of \(i\), one bit locating \(s\) within that scale, \(r\), the sign from Xenon's equation and the low \(K\) bits of \(d-1\).

Within a record, [Ginger's equations](ZelkovaPrime.lean) give a common value of \(q+ek\), with
\[
 k\equiv 2\pmod4,\quad k<2^{r+1},\quad
 q<2^{s+r},\quad q<2^{s+A-r},\quad qd\equiv1\pmod{2^{s+r}} .
\]
All products \(ek\) agree modulo \(2^K\). When \(K>s+r\), the shared low bits already determine \(q\) exactly by its size and inverse relation. Since all the exponents are odd and agree modulo \(2^a\), the coefficients \(k\) agree modulo \(2^a\). See [the transfer lemma](ZelkovaTransfer.lean).

For three entries \(i_0,i_1,i_2\), form the determinant
\[
 \Delta=(k_1-k_0)(i_2k_2-i_0k_0)-(k_2-k_0)(i_1k_1-i_0k_0).
\]
Expanding \(D\Delta\) replaces each difference \(i_jk_j-i_0k_0\) by the corresponding difference of products \(e_jk_j-e_0k_0\), since the cross terms with \(E\) cancel. Hence \(2^{K+a}\mid D\Delta\) and \(2^K\mid\Delta\). The [second identity](ZelkovaDet.lean) is
\[
 e_0\Delta=(q_0-q_1)(i_2-i_0)k_2-(q_0-q_2)(i_1-i_0)k_1 .
\]
The [size bound](ZelkovaSize.lean) gives \(|e_0\Delta|\le2^{s+w+A+2}\). Since \(e_0\ge2^s\), [the determinant vanishes](ZelkovaLine.lean).

If two distinct positions are available, fix them as \(i_0,i_1\). Reducing the identity \(\Delta=0\) modulo \(k_2\) shows that every coefficient divides
\[
 M=k_0 k_1|i_1-i_0|,\qquad 0<M<2^{w+2A+2}.
\]
This also holds for the two fixed coefficients. [Equal coefficients force equal positions](ZelkovaLine.lean) by cancelling \(Dk\) modulo \(2^K\). Thus the positions [inject into the divisors](ZelkovaFiber.lean) of one integer. Finally, [count the records](ZelkovaCover.lean) with Quill's estimate on low bits. Overlaps between records only increase the upper bound.

## Checks

Lean 4.33.1 checks 10 modules and 20 axiom reports with prebuilt dependencies. For the portable chain extract the complete Xeranthemum archive and the latest additions together, then use `bash ember-next/zelkova/verify-all.sh` with the [pinned dependencies](../camellia/README.md).

[check.py](check.py) tests the relaxed equations in 217 groups with 755 positions and 729 triples. A second check examines the divisibility argument in small boxes, finding 290,824 matching pairs and 137,223 triples. These synthetic tests omit some arithmetic and path hypotheses and supply no example of a prime failure.
