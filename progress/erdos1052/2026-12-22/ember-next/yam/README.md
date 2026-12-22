# Two endpoint bounds for every height failure

[YamBounds.lean](YamBounds.lean) proves the following consequence of `PoppyBad e d`. Take \(j=\mathrm{bayWidth}(d)\), \(h=\mathrm{bayHeight}(d)\), \(u=|e-2j|\), \(2m=e+u+4-4h\) and \(W=2^{m-2}\). Write \(D=2^j-d\). Define \(q=(2^uD^2+1)/d\) when \(2j\le e\) and \(q=(D^2+2^u)/d\) otherwise. Then
\[
                   W<(q-W)^4,\qquad 4W<(4W-q)^2 .
\]
The hypothesis includes the restricted five-prime data and the zero odd cost condition. The general height inequality remains open.

## Proof

[Waterlily](../waterlily/README.md) gives the second inequality. On the lower side [Xylosma](../xylosma/README.md) already gives \(2W<(q-W)^3\). The new work handles \(e<2j\). Set \(z=q-W\), an odd positive integer. [YamUpper](YamUpper.lean) checks that \(W\ge4\). Suppose \(z^4\le W\).

* [YamError](YamError.lean) proves \(9m+8<h\). Hence for \(v\le4m+3\) the scaled error \(2^{2v}(2^u+qD)\) stays below \(2^j\). [YamData](YamData.lean) uses this precision to read a prefix of \(d-1\) from consecutive squares bracketing \(2^{2v}q/W\).
* For \(z=1\), set \(R=128W^4\) and \(N=R+64W^3-16W^2+8W-5\). [YamFourth](YamFourth.lean) places \(R^2q/W\) strictly between \(N^2\) and \((N+1)^2\). The prefix \(2^hR-N-1\) ends in 0100. [YamOne](YamOne.lean) excludes its middle run of length one.
* For \(z>1\), [YamSecond](YamSecond.lean) supplies legal binary words \(Y=2W(2^h-1)-z\) and \(P=4WY+z^2-1\). In these words each maximal run of ones has length divisible by four. The odd \(Y\) ends in 1111, so write \(z=1+2^a t\) with \(a\ge4\) and \(t\) odd. [YamOdd](YamOdd.lean) and [YamTail](YamTail.lean) show that the odd word \(P/2^{a+1}\) forces \(t\equiv7\bmod8\).
* Put \(R=16W^3\) and \(N=R+8W^2z-2Wz^2+z^3\). [YamThird](YamThird.lean) and [YamCompare](YamCompare.lean) bound \(N^2-R^2q/W=20W^2z^4-4Wz^5+z^6\) strictly between zero and \(2N-1\). [YamNext](YamNext.lean) therefore reads the prefix \(2^hR-N=2W(P+1)-z^3\). Dropping its last \(a\) bits gives residue \(-1-3t\equiv2\bmod8\). [YamConflict](YamConflict.lean) rules out that isolated one.

## Checks

Local Lean 4.33.1 with prebuilt dependencies. Each replay uses a clean output directory. See [portable replay](fresh.log), [original replay](original.log) and [theorem reports](modules.txt). Run `python3 -B audit.py` and `python3 -B check.py` from this directory. The integer checks cover 147 unit gaps and 217,622 larger gaps, including 3,266 that reach the final forbidden word. They are independent sanity checks. Lean proves the unbounded result.
