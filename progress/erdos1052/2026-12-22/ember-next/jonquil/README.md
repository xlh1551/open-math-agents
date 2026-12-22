# Two excluded families of squares

Use [the standing hypotheses](../camellia/README.md). Write \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\). Suppose \(4h+\lfloor\log_2e\rfloor>e+15\) and \(e<2j\). Put
\[
 u=2j-e,\quad 2t=u+1,\quad B=2^u,\quad D=2^j-d,\quad q=(D^2+B)/d .
\]

**Theorem.** [For every integer \(v\ge0\)](JonquilGap.lean),
\[
 q\ge B+9,\qquad q-B\notin\{(2^v-1)^2,(2^v+1)^2\}.
\]
No primality or factorization hypothesis on \(e\) is needed. This only excludes the two displayed families of squares. The general [height estimate](INDEX.md) remains open.

## Proof

Let \(g=e+4-4h\), \(2m=u+g\). [Endive](../endive/EndiveWidth.lean) gives \(g\ge u+4\), so \(2^{m-2}\ge B\). By the [quotient band](../lantana/LantanaBand.lean), \(q>2^{m-2}\). We have \(q\equiv B+1\bmod8\), and the earlier exclusion of \(B+1\) yields \(q\ge B+9\).

For \(v\ge t\), use [Hawthorn](../hawthorn/README.md) with \(R=\pm2^{v-t}\). [The low cases](JonquilPower.lean) start with \(v=0\), which has even candidates. For \(v=1<t\) only \(B+9\) needs attention. Here \(u\ge3\), so [the root congruence](../lantana/LantanaUnique.lean) gives \(d\equiv9\bmod64\), impossible by [Sycamore](../sycamore/SycamoreFifteen.lean).

For \(2\le v<t\) write \(q=B+T^2\), \(T=2^v\pm1\). The same root argument gives \(d\equiv T^2\bmod 2^{2v+2}\) with \(2(T^2-1)<2^{2v+2}\). Thus \(T^2\equiv1\bmod15\), excluding [the plus sign](JonquilPlus.lean) in each of the four phases. For the minus sign the run condition gives \(v\equiv1\bmod4\) directly by `lantana_upper`, so \(v\ge5\).

Now \(B<q<2B\), and \(2^m<4q\) forces \(m=u+2\). The stronger Endive bound at \(e\equiv1\bmod4\) [forces](JonquilScale.lean) \(e\equiv3\bmod4\), so \(u=g-4\equiv3\bmod4\) and \(t\) is even. Put \(k=t-v\), which is odd, and
\[
 X=2^{j-h},\quad Y=D-X,\quad Z=2^{2k+1},\quad V=2^{2v}.
\]
Then \(0\le Y<X,\ ZV=4B\), and the quotient band gives
\[
 (T^2-1)X^2<B(2X+Y)Y<T^2X^2 .
\]
Since \(3V/4<T^2-1\) and \(T^2<V\), [multiplication and cancellation](JonquilRatio.lean) yield \(X<ZY<2X\). But [the parent position](JonquilPosition.lean) would then require \(2k+1\equiv1\bmod4\), impossible for odd \(k\). This completes [both exclusions](JonquilSquare.lean).

## Verification

Lean 4.33.1 checks seven modules and 12 theorem reports with prebuilt dependencies. For a portable replay extract the complete Xeranthemum base with the latest additions and run `bash ember-next/jonquil/verify-all.sh` with [the pinned dependencies](../camellia/README.md). The [independent checks](check.py) test 256 low remainders and 2,688 open intervals, 1,381 of which contain integers. They use exact integer square roots and are separate from the proof.
