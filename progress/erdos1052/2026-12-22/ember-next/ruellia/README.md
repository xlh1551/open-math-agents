# A uniform upper bound from a second square comparison

Under [the restricted hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`, [**rll_uniform**](RuelliaUniform.lean) removes both exceptional residue classes from the stronger [Pavonia](../pavonia/README.md) bound. Write \(e=\nu_2(n)\), \(j=\operatorname{bayWidth}(d)\) and \(h=\operatorname{bayHeight}(d)\). Assume
\[
 e<2j,\qquad 4h+\lfloor\log_2 e\rfloor>e+15 .
\]
Let
\[
 \delta=2e-4h-2j,\quad t=\delta/2+3,\quad
 k=4\lfloor(\delta+16)/8\rfloor+1,\quad \beta=(2^j-d)/2^{j-h}.
\]
Then
\[
 \boxed{\delta\ge44,\qquad 1+2^{-k}\le\beta<2-2^{-\lfloor t/2\rfloor}.}
\]
The [gap bound](../olearia/README.md) and [lower endpoint](../malva/README.md) are unchanged. At \(\delta=44\) this gives \(1+2^{-29}\le\beta<2-2^{-12}\). The argument works for every remaining gap and leaves an interior interval. Whether gap 44 occurs, the general height estimate and Erdős 1052 remain open.

## Why the prefix cannot be all ones

Let \(p_i=\lfloor2^i\beta\rfloor\), \(c_i=2^{i+1}-1-p_i\), \(m=2j-e+t-1\) and \(n_i=\lfloor(q-1)/2^{m-i}\rfloor\), with \(q\) from the upper failure record. We must rule out \(c_{\lfloor t/2\rfloor}=0\). If it holds, take the [last zero](RuelliaLast.lean) at depth \(a<t\), using \(c_t>0\). By [Quisqualis](../quisqualis/README.md), \(K=2a+2<m\). Write \(I=m-K\).

### A second square comparison

For \(0\le i\le I\), set
\[
 C_i=c_{a+i},\qquad S_i=n_{K+i}+c_{K+i}-2^{K+i}.
\]
The [prefix constraints](RuelliaRecord.lean) give \(C_1=1\) and \(S_{i+1}\ge2S_i\). Modulo 15, each \(C_i\) belongs to \(R=\{0,1,3,7\}\), each \(S_i\) belongs to \(R+R\) and \(S_I\) belongs to \(R\). In particular \(S_i\) avoids 11, 12 and 13. Put \(b_i=0\) if \(15\mid C_i\), and \(b_i=1\) otherwise. A [square expansion](RuelliaSquare.lean) and [rescaling](RuelliaScale.lean) give
\[
 (2C_i+b_i)^2<4\cdot2^i(S_i+2),\qquad 2^iS_i<(C_i+1)^2.
\]
The last inequality strengthens at the endpoint to \(2^I(S_I+1)<(C_I+1)^2\).

Appending a zero requires a parent divisible by 15. Hence a first zero in the bits of \(C_I\) has position \(r\ge5\) with \(r\equiv1\pmod4\), counting from one. [The induction](RuelliaSecond.lean) excludes a second zero at any position \(v\). If \(v<2r\), the parent bound and doubling would force \(S_v\equiv13\pmod{15}\). If \(v\ge2r\), the only surviving residue is 14. It cannot be terminal, and the next residue then requires \(S_{v+1}>2S_v\), contradicting the upper square comparison.

With \(N=2^I\) and \(B=C_I+1\), [the endpoint classification](RuelliaClassify.lean) now forces
\[
 N(S_I+2)=B^2.
\]
Either \(I\equiv1\pmod4\) and \(B=N\), or \(I\equiv3\pmod4\), \(I\ge2r+1\) and \(B=N-2^{I-r}\). In both cases \(S_I\) and \(c_m\) vanish modulo 15.

### Reading a later digit

Set \(W=2^{a+2}\). The [gap](RuelliaClose.lean) \(Y=WB-c_m-1\) satisfies \(1\le Y<W\). [Choose](RuelliaLocate.lean) \(z=2^s\) with \(W\le zY<2W\). Then \(c_{a+I+s}+2=zB\), so \(z\bmod15\) is 1 or 8. With \(p=p_m\) and \(U=2^{m+2}=W^2N\), [the square identity and bounds](RuelliaValue.lean) give
\[
 p^2+Y(2WB-Y)=Uq,\qquad (zp+1)^2<z^2Uq<(zp+4)^2.
\]
The [error estimate](RuelliaRead.lean) therefore puts \(p_{m+s}=zp+b\) with \(b\in\{1,2,3\}\). As \(h\equiv1\pmod4\), the prefix \(Z=\lfloor(d-1)/2^{j-h-m-s}\rfloor\) satisfies \(Z\equiv z-b-1\pmod{15}\). [None of the six choices](RuelliaBeyond.lean) puts \(Z\) in \(R\). This contradiction proves the strict upper bound.

The [independent arithmetic check](check.py) tests the inequalities through depth 256 and checks 22,680 dyadic endpoint examples. The Lean argument applies at arbitrary depth.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
