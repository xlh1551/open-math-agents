# A twelvefold improvement in the path inequality

Under [Camellia's restricted five-prime hypotheses](../camellia/README.md), let \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(u=|e-2j|\), and \(g=e+4-4h\). Let \(N\) count the nodes in the forest of \(d\), and put \(r=j-h+2-N\).

If \(4h+\lfloor\log_2 e\rfloor>e+15\), [winter_count](WintergreenCount.lean) proves at every width
\[
\boxed{e<gr^2},\qquad r\equiv1\pmod4,\qquad
4e+60\le8r^2+(u+g+100)r+43u+31g.
\]
[Daffodil](../daffodil/README.md) gave \(e<12gr^2\). The new inequality forces \(r>\sqrt{e/g}\), increasing the old lower limit on \(r\) by a factor of \(\sqrt{12}\). It applies on both sides of \(2j=e\), including composite \(e\). It needs no short signed residue.

[WintergreenHeight.lean](WintergreenHeight.lean) gives a sufficient test for the height inequality using the three conclusions above and the earlier \(12e<25N^2\). Intermediate path lengths remain possible. The general height estimate and the original cost bound are open. See the [results guide](INDEX.md).

## Counting whole blocks

Write \(L=j-h+1\), \(D=2^j-d\), \(R=2^L-D\), \(2f=u+g\). Write \(w\) for the number of ones in binary. Daffodil identifies \(r=w(R)\). Since \(2^{L-1}\le D\) and \(R\) is odd, the low \(L\) bits of \(d-1\) have a zero at the top and form the even word \(R-1\). [WintergreenWord.lean](WintergreenWord.lean) uses Verbena to show that this word can be built by appending zeros and groups of four ones. Thus
\[
R=1+15\sum_i 2^{b_i},\qquad b_1\ge1,\quad b_i+4\le b_{i+1},\quad r=1+4t
\]
for \(t\) blocks, with the first condition vacuous when \(t=0\).

Each block in \(15R\) contributes a shift of 225, a number of weight four. Even if one set bit of \(R\) at position \(y\) must be removed from \(15R\), the result has weight at most \(r+6\). [WintergreenRemove.lean](WintergreenRemove.lean) and [WintergreenLabel.lean](WintergreenLabel.lean) check this using \(w(225-2^c)\le7\) for \(0\le c<4\) and a separate argument for the units bit. [WintergreenSelect.lean](WintergreenSelect.lean) verifies that the chosen bit really is set.

## Controlling the spaces between blocks

Suppose \(L>4f+3\). Take \(M=L-f-1\) and \(P=(R-1)\bmod 2^M\). A block starting at \(b<M\) is processed with \(a\) the first position after the preceding block, initially 1. Let
\[
C(a)=\begin{cases} f-6& 2^9\mid\lfloor(d-1)/2^a\rfloor,\\0&\text{otherwise}.\end{cases}
\]
If \(b-a\ge9\), then \(C(a)=f-6\) and \(C(b+4)=0\). Indeed, having nine zeros on both sides would imply \(11\mid15\) by the divisibility test at 11 applied at both cuts. See [WintergreenIsolate.lean](WintergreenIsolate.lean).

[WintergreenPiece.lean](WintergreenPiece.lean) gives a contribution \(U\) with \(w(U)\ge1\) and \(b\le a+f+2w(U)\). Completing the block adds a shift of \(2^c-2\) where \(c=\min(4,M-b)\). This preserves the lower bound on its weight and keeps contributions disjoint. Whether \(b-a\le8\) or \(b-a\ge9\), [WintergreenBlock.lean](WintergreenBlock.lean) proves for the completed contribution
\[
2(b+4)+C(b+4)\le2a+4w(U)+f+14+C(a).
\]
The \(C\) terms cancel between consecutive blocks. [WintergreenRecover.lean](WintergreenRecover.lean) performs this induction without a list of bit positions. [WintergreenSquare.lean](WintergreenSquare.lean) gives \(S,V\) with \(0\le S\le R^2\) and
\[
\begin{aligned}
S+2^{L+1}V&=2^{L+1}P,\\
4w(R^2-S)&\le4r+(r+6)(r-1),\\
8\lfloor\log_2 P\rfloor+16&\le16w(V)+(f+14)(r-1)+4f.
\end{aligned}
\]
The product bound counts every block, including the portion above \(M\).

## Closing the estimate

Daffodil gives \(w(V)\le w(R^2-S)+f\) and \(L\le2f+3+\lfloor\log_2 P\rfloor\). Thus [WintergreenRaw.lean](WintergreenRaw.lean) proves
\[
8L+30\le 4r^2+(f+50)r+35f,
\]
which also holds directly when \(L\le4f+3\). Use \(e+g\le4L+2u\) to obtain the displayed inequality for \(4e+60\).

[WintergreenScale.lean](WintergreenScale.lean) assumes \(gr^2\le e\). Earlier results give \(e\ge524599\), \(223u<e\) and \(16384g\le e\), so \(1250r\le e\) and \(128gr\le e\). For \(g\ge4\), the quadratic bound from Iris gives \(100ur\le123e\). At \(g=3\), its stronger endpoint bound \(u^2\le3e+9u\) gives \(100ur\le101e\). Each case contradicts the inequality for \(4e+60\).

## Verification

Lean 4.33.1 checks 17 modules with 27 theorem reports. The two stage replays use empty output directories and prebuilt dependencies. Run `python3 -B check.py` for independent integer tests. The 10,619 synthetic recoveries include 10,324 with nonzero subtractions and 5,152 with a split block. The script also checks 5,916 endpoint contradictions. These test the intermediate estimates. They give no examples of height failure.
