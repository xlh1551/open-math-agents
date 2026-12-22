# Square-root separation for every prime failure

For a failure of \(4h+\lfloor\log_2 e\rfloor\le e+15\) under the [restricted five-prime hypotheses](../camellia/README.md), take \(j=\mathrm{bayWidth}(d)\), \(h=\mathrm{bayHeight}(d)\). Suppose \(2j\le e\) and put
\[
 u=e-2j,\quad g=e+4-4h,\quad m=(u+g)/2,\quad W=2^{m-2},\quad
 q=\frac{2^u(2^j-d)^2+1}{d}.
\]
[EuphorbiaSquare](EuphorbiaSquare.lean) proves
\[
               3g\le5u+22\quad\Longrightarrow\quad
               (q-W)^2>W,\qquad (4W-q)^2>4W .
\]
Both inequalities hold whenever **the exponent \(e\) is prime**. In that case the [prime data](../ginger/GingerData.lean) put every failure on this side, with \(u\ge\lfloor\log_2 e\rfloor+3\) and \(g+12\le\lfloor\log_2 e\rfloor\). No assumption on a rational approximation is needed. This is a stronger necessary condition on a possible failure. The middle range of \(q\) remains open.

## Comparing two binary words

[Waterlily](../waterlily/README.md) gives the second bound. Write \(w=m-2\), so \(3g\le5u+22\) is equivalent to \(3w\le4u+5\). If \(z=q-W\) satisfies \(z^2\le W\), [Delphinium](../delphinium/README.md) gives
\[
 z=1+V+2^L s,\quad V=2^v,\quad s\ \text{odd},\quad
 4\le v<L,\quad v\equiv0,\ L\equiv1\pmod4,\quad 2L<w.
\]
Put \(D=d-1\). Both \(D\) and \(Y=2W(2^h-1)-z\) have maximal runs of ones of length divisible by four. The root congruence gives
\[
          (1+V)(d+2^Ls)\equiv1\bmod2^r\qquad(r\le\min(u,L+v)).
\]
[EuphorbiaMultiple](EuphorbiaMultiple.lean) takes \(a=v\lfloor L/v\rfloor,\ b=a+v,\ C=2^a\). Thus \(a<L<b\).

### Odd quotient

If \(\lfloor L/v\rfloor\) is odd then \(C+1=(1+V)H\) with \(0<2H<C\). [EuphorbiaOdd](EuphorbiaOdd.lean) uses \(r=L+1\) to obtain \(d+C+2^L\equiv H\bmod 2^{L+1}\). Hence \(D+(C+1-H)\) is an odd multiple of \(2^L\). Since \(C/2<C+1-H\le C\), [EuphorbiaRun](EuphorbiaRun.lean) finds a run of \(L-a\) ones starting at bit \(a\), just above a zero. Its length is 1 modulo 4, which is impossible.

### Even quotient

If \(\lfloor L/v\rfloor\) is even, write \(C=1+(1+V)H\) and \(A=C-H\). Then \((1+V)A=1+2^b\). Since \(a\ge2v\), we have \(b+1\le u\). [EuphorbiaEven](EuphorbiaEven.lean) obtains \(d+2^Ls\equiv A+2^b\bmod 2^{b+1}\). Let \(x=\lfloor D/2^L\rfloor,\ y=\lfloor Y/2^L\rfloor,\ k=b-L,\ T=2^k\). The inequality \(0<A\le2^{L-1}\) ensures that bit \(L-1\) of \(D\) is zero. Thus the run restriction holds for \(x\) as well. [EuphorbiaCut](EuphorbiaCut.lean) gives
\[
    x+s\equiv T,\qquad y+1+s\equiv0,\qquad x+1\equiv y+2+T\pmod{2T}.
\]
Here the second congruence follows from the formula for \(Y\). The number \(y\) is even, so the run above its low zero has length divisible by four. Thus \(\nu_2(y+2)\equiv1\bmod4\). But \(k\equiv3\bmod4\), so the right-hand side has valuation \(\min(\nu_2(y+2),k)\), at most \(k\) and never divisible by four. This contradicts \(4\mid\nu_2(x+1)\). See [EuphorbiaConflict](EuphorbiaConflict.lean) and [EuphorbiaRigid](EuphorbiaRigid.lean).

## Checks

Local Lean 4.33.1 with prebuilt dependencies. See the [portable replay](fresh.log), [original replay](original.log) and [integer checks](check.py). The latter check 13,056 odd and 11,968 even quotient cases. They test the arithmetic separately from the general proof.
