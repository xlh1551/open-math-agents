# A rational residue bound with separate bit lengths

Assume a possible lower height failure with the Sweetpea data. Write
\[
u=2w+t,\quad S=\left\lfloor\frac{w}{g+t+1}\right\rfloor .
\]
Suppose \(P,\delta\) are signed integers, \(P\) odd, and
\[
Pq\equiv\delta\pmod{2^w},\qquad |P|\le2^L,\quad |\delta|\le2^b,\quad b\le L .
\]
Then [TuberoseSigned](TuberoseSigned.lean) gives
\[
33^bS\le 2^{23}\big(13\,500\,000+18(L-b)\big)40^b.
\]
In particular, with \(b\) fixed, \(S\) is at most linear in the bit bound \(L\) on the multiplier. No coprimality hypothesis is needed.

[TuberoseLog](TuberoseLog.lean) proves that \(L-b\le16384\cdot2^r\) implies
\[
18\lfloor\log_2 S\rfloor\le840+5b+18r .
\]
With equal bit bounds take \(r=0\) and \(b=L\). This improves the coefficient of \(L\) in [Queenflower](../queenflower/README.md) from \(295/324\) to \(5/18\). At prime exponents [TuberoseMultiplier](TuberoseMultiplier.lean) permits the congruence \(P(3-ek)\equiv\delta\bmod 2^w\). Logarithms here follow Lean's convention of value zero at zero.

## Proof

1. Account for the sign and remove common odd prime factors by [descent](TuberoseLower.lean). When the positive residue \(Q\) is 1, the signed inverse bound gives \(S\le4L+2\). Otherwise put \(M=\lfloor\log_2Q\rfloor+1\le b\). The [short case](TuberoseShort.lean) also handles \(S/2<L+C_M+M\), where \(C_M\) counts the possible Quill words of length \(M\).
2. In the [long case](TuberoseWindows.lean), the initial inverse gives a period \(\ell\le C_M\) with \(Q\mid2^\ell-1\). Write \(H=2(g+t+1)\ge10\). The [expansion](TuberoseCharge.lean) has precision \((n+1)w\) and numerator bounded strictly by \(2^{nw+(3n+3)(L+5)H+1}\). Redbud gives \(Q^{n+1}\mid(2^\ell-1)^3\).
3. Comparing powers gives \((3n+3)(L+5)\le9\ell(L-M+7)\). Apply [Salvia](../salvia/README.md) and cancel \(nw\) to obtain the [estimate](TuberoseScale.lean)
\[
S\le\ell\big(18(L-M)+13\,500\,000\big).
\]
4. With \(K=13\,500\,000+18(L-b)\), [induction](TuberoseGrowth.lean) gives \(33^r(18r+K)\le K40^r\). Use \(r=b-M\) and \(33^MC_M\le2^{23}40^M\) to finish. The logarithmic corollary uses \((13\,800\,000\cdot2^{23})^{18}<2^{841}\).

The estimate is conditional on a short congruence. Its existence at a useful size for general exponents remains open. Run `python3 -B check.py` for sample arithmetic checks. See [the proof guide](INDEX.md) for verification and context.
