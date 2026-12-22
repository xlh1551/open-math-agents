# Signed interval and a composite example

Use the [standing hypotheses](../camellia/README.md), with \(e=v_2(n)\), \(j\) the bit length of \(d\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2e\rfloor\), \(g=e+4-4h\) and \(u=e-2j\). Let \(R\) be any integer congruent to \(2^{\lfloor e/2\rfloor}\) modulo \(e\).

**If \(e\le2j+s\) and \(-993\le R\le2195\), then \(4h+s\le e+15\)** whenever at least one of these additional conditions holds.

* \(e<2^{39}\).
* \(g<27\).
* \(u\ge29\).

This is [calendula_height](CalendulaHeight.lean). It includes the case \(e<2j\) when the first or second condition holds. The result is conditional on the stated range. The [general height bound](INDEX.md) remains open.

## A larger interval for each extra pair of bits

For \(29+2k\le u\le s\), [calendula_far](CalendulaHeight.lean) excludes the interval
\[
 -993\cdot 2^k\le R\le2195\cdot2^k
\]
at every failure. To see why, let \(Y=2^{(u-1)/2}\), \(B=2Y^2\), \(Q=1+2(Y-R)^2\). Under the failure hypotheses \(u\) is odd. We have \(Y\ge16384\cdot2^k\). Thus the assumed interval gives
\[
 14189Y\le16384|Y-R|\le17377Y.
\]
[Squaring](CalendulaWindow.lean) gives \(3B+4\le4Q\) and \(8Q\le9B\). At \(Y=16384\) both integer endpoints are exact for this comparison. Extending the interval by one unit at either end would invalidate a comparison.

Since \(B\le e\), [the residue and parity argument](CalendulaScaled.lean) forces \(q=Q\), contradicting [Bellflower's middle interval](../bellflower/BellflowerMiddle.lean). For the first two cases of the main theorem, [Dill](../dill/README.md) forces \(u\ge29\) at a failure.

## Example checked in Lean

At \(e=565{,}597{,}843=10{,}369\cdot54{,}547\), we have \(s=29\) and \(R=-343\). [CalendulaExample](CalendulaExample.lean) checks the congruence in 29 steps using [successive squaring](CalendulaMod.lean). For **every \(j\ge282{,}798{,}907\)** it proves the height bound under the standing assumptions. The lower endpoint has \(u=29\), one beyond the cutoff in Dill. Neither existence of a witness nor exceptionality at a smaller width is asserted.

## Verification

Lean 4.33.1 checks 5 modules and 10 theorem reports with prebuilt dependencies. Extract the complete Xeranthemum base and latest archive of additions together, then run `bash ember-next/calendula/verify-all.sh` with the [pinned dependencies](../camellia/README.md) for the portable chain. [check.py](check.py) independently takes integer square roots for 4,097 intervals, tests 98,859 signed samples and checks the example.
