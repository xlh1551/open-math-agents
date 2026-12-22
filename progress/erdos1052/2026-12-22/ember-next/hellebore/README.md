# Four possible fractions near the width limit

Assume a restricted failure. Put \(j=\mathrm{bayWidth}(d),\ u=|e-2j|,\ g=e+4-4h,\ D=(3e+2u)g-2u^2\). In this section \(D\) measures slack in the width inequality. In particular \(D>ug\).

[The conclusion](HelleboreApprox.lean) when \(u>2g\) is \(e=2j+u\) and, with \(n=\lfloor j/u\rfloor\),
\[
 u|3e-ku|<2D,\qquad k\in\{6n+4,6n+5,6n+7,6n+8\}.
\]
Equivalently the fractional part of \(j/u\) has distance less than \(D/(3u^2)\) from at least one of \(1/6,1/3,2/3,5/6\). This is informative near the largest permitted \(u\). It does not require a prime exponent or any shortage of changes in the binary word.

## Proof

[Extract the data](HelleboreData.lean) and [run the recurrence](HelleboreRun.lean) as in [Iris](../iris/IrisGrowth.lean). Write \(w=j\bmod u,\ m=\min(w,u-w)\). On the left, \(w=m,\ J=(2n+1)g\). On the right, \(w=u-m,\ J=(2n+3)g\). Set \(F=J+2(n+1)g\).

[The terminal record](HelleboreTerminal.lean) retains both coordinate exponents and gives
\[
 m<(n+1)g,\quad u+4\le2m+J,\qquad
 (m\ge3,\ 3m+3\le u)\ \Longrightarrow\ u+2m<F.
\]
[Multiply by the gap](HelleboreTable.lean) and use \(Ju\le(e+u)g,\ Fu\le(2e+u)g,\ 2(n+1)gu\le(e+u)g\).

* When \(u\le3m+2\), these estimates give \(u|6m-2u|<2D\). This gives offsets 5 and 7.
* When \(u\ge3m+3\), they give \(u|6m-u|<2D\). For \(m\le2\), use \(6m\le u+3\). These are offsets 4 and 8.

The additional estimate \((F+4m+2)u\le(4e+u)g\) assumes \(4m\ge u\). The four-fraction conclusion uses only the first three estimates.

[Tests](check.py) exercise 801,662 arithmetic records across all four offsets. They test the implications among the numerical hypotheses. They do not assert the existence of any failure. See [portable](fresh.log) and [original](original.log) replays.
