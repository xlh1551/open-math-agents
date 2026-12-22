# Four set bits in any small gap on the lower side

[FuchsiaRecord](FuchsiaRecord.lean) proves a necessary condition for a failure of the [restricted height inequality](../camellia/README.md). Assume \(e=2j+u\), take \(m=j+u+2-2h\), \(w=m-2,\ W=2^w\), and set
\[
 q=\frac{2^u(2^j-d)^2+1}{d},\qquad z=q-W.
\]
If \(z^2\le W\), then \(z\) has **at least four set bits**. Numbering from zero on the right, the first four are at
\[
 0,\ v,\ L,\ L+i,\qquad
 4\le v<L,\quad v\equiv0,\quad L\equiv i\equiv1\pmod4,\quad 2(L+i)<w.
\]
A fifth bit, if present, must be a distance of 1 modulo 4 from the fourth. These conclusions hold for all lower widths, including composite exponents outside [Euphorbia](../euphorbia/README.md).

## Why the fourth bit must exist

[The first square comparison](FuchsiaRead.lean) gives \(Y+z=2W(2^h-1)\). The binary words \(D=d-1\) and \(Y\) have all maximal runs of ones of length divisible by four. Hence \(15\mid Y\). Since \(h\equiv1\pmod4\), this implies \(z\equiv2W\pmod{15}\), so \(3\mid q\). The [residue calculation](FuchsiaPhase.lean) forces \(j\) odd, hence \(w\) even. [FuchsiaData](FuchsiaData.lean) also keeps
\[
                  dz\equiv1+2^u d^2\pmod W.
\]
The quadratic term matters especially when \(u<w\).

The [initial run](FuchsiaOdd.lean), the [two-bit exclusion](../delphinium/DelphiniumTwo.lean) and [a second run](FuchsiaBits.lean) give \(z=1+2^v+2^Ls\) with \(s\) odd. If \(s=1\) then \(z\equiv4\pmod{15}\), whereas \(2W\) is 2 or 8 modulo 15. [FuchsiaThird](FuchsiaThird.lean) rules this out.

## Precision after each cut

Write \(s=1+2^i f\) with \(f\) odd. For \(y_p=\lfloor Y/2^p\rfloor\) the [first cut](FuchsiaTop.lean) and [next cut](FuchsiaNext.lean) give
\[
 y_L+1+s\equiv0\pmod{2^{w-L}},\qquad
 y_{L+i}+1+f\equiv0\pmod{2^{w-L-i}}.
\]
Because \(2^{L+i}<z\), the small square hypothesis gives \(2(L+i)<w\). Thus the first congruence determines the exact order of \(y_L+2\) as \(i\). The low zero of \(y_L\) makes that order 1 modulo 4. When \(f>1\) the same argument places the next set bit. The theorem records \(f=1\) separately.

This reduction leaves the contradiction for a general lower width open.

## Verification

Lean 4.33.1 with prebuilt dependencies. The [portable replay](fresh.log) and [original replay](original.log) compare all 11 axiom reports. [Arithmetic checks](check.py) cover the six compatible phases, 36,960 constructed gaps and 73,920 cuts. These tests use synthetic inputs without assuming full failure data.
