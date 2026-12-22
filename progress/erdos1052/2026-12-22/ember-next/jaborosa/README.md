# An isolated residue in the middle half

Let a failure have width \(j\), gap \(u=|e-2j|\), grade \(g=e+4-4h\), remainder \(w=j\bmod u\), and \(m=\min(w,u-w)\). Consider the range
\[
                 (4e+u)g\le3u^2,\qquad 4m\ge u.
\]
[The window theorem](JaborosaWindow.lean) gives \(u\le3m+2\). It also provides a terminal record satisfying \(Ta^2\equiv1\pmod{15}\). This is the input for the phase calculation.

Use the [terminal record](../hellebore/HelleboreTerminal.lean) with exponents \(A,C\) and \(F=J+2(n+1)g,\ n=\lfloor j/u\rfloor\). Write \(v=u-2m,\ l=\min(m+1,v),\ Z=Ta^2\).

1. [Bound the exponents](JaborosaSize.lean) to get \(F\le u+2m\) and \(F+4m+2\le3u\). The first uses \(4m\ge u\) and \(u>2g\). The second uses the last inequality in [the width table](../hellebore/HelleboreTable.lean).
2. The relation \(2^mT=1+ab<2^{A+C}\) gives \(2^uZ^2<2^F\). Thus \(2Z<2^l\). In particular \(Z<2^m\), so [the obstruction](../iris/IrisObstruction.lean) excludes \(3m+3\le u\).
3. [The terminal identity](JaborosaIsolate.lean) gives \(qZ+2^{m+1}T=1+2^{2m}T^2+2^v a^4\). Since \(qd\equiv1\pmod{2^u}\), we have \(d\equiv Z\pmod{2^l}\). The low \(l\) bits of \(d-1\) have value \(Z-1\), with leading bit zero. The whole word and the even prefix starting at that zero are multiples of 15. Hence \(Z-1\) is a multiple of 15 by [subtraction](JaborosaBound.lean).

[Tests](check.py) cover 8,309 numerical records in the specified range and 679 examples of the terminal identity. These are checks of the separate implications. See [portable](fresh.log) and [original](original.log) replays.
