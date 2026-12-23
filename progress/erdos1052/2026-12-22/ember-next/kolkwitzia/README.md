# A necessary gap between primes with primitive root 2

[**kol_width**](KolkwitziaInterval.lean) applies under the [restricted five-prime hypotheses](../camellia/README.md). Write \(e=\nu_2(n)\), \(j=\text{bayWidth}(d)\), \(h=\text{bayHeight}(d)\), \(s=\lfloor\log_2 e\rfloor\). Assume
\[
 e<2j,\qquad 2e-4h-2j<24,\qquad 4h+s>e+15.
\]
There must be a positive integer \(r\) such that
\[
 T\mid r,\qquad 130000000000r+2534\le s,\qquad
 T=2528760948139150268710991174144187693300.
\]
Every odd prime \(p\le 60000000000r+2\) for which 2 is a primitive root satisfies \(p-1\mid r\). In particular **no such prime lies in**
\[
 (r+1,\ 60000000000r+2].
\]

To exclude these failures it would suffice to find one such prime in the displayed interval for every positive multiple of \(T\). Infinitude alone would leave the interval question open. The general height bound and Erdős 1052 remain open.

## How the interval arises

[Hebe](../hebe/HebeLift.lean) supplies a record with depth \(a\). Set \(N=a-1260\), \(F=60000000000\), \(J=65000000000\). Work with two sequences of unrounded prefixes of \(d-1\).

1. [Words](KolkwitziaWords.lean) and [Runs](KolkwitziaRuns.lean) use the [Juncus block theorem](../juncus/JuncusTiles.lean) to group the first \(N\) bits into maximal runs. During a low run, the low prefix appends ones and the high prefix appends zeros. A high run reverses the roles. Each nonfinal run has length divisible by 60, with at least 60 flanking zeros on its own side. Orders modulo 19 and 29 force divisibility by 1260. Subtraction gives the same for the clipped final run.
2. [Start](KolkwitziaStart.lean) shows the first run is low. For its length \(r\), the [Ilex bounds](../ilex/IlexDouble.lean) give \(132910002225r<2a\), hence \(Jr\le N\). The low prefix starts with at least \(Fr\) trailing zeros. The initial high prefix \(W\) satisfies \(2^D+1\mid W\) for each power of two \(D\) with \(2D\le r\).
3. [Lift](KolkwitziaLift.lean) considers three successive runs, low \(r\), high \(c\), low \(z\). Put \(P=2^rW\), \(Q=2^cP+2^c-1\) and \(w=\min(r,z)\). Every power of two at most \(w\) divides \(c\). Indeed if \(D\mid c\) but \(2D\nmid c\) for \(2D\le w\), then \(Q\equiv-2\pmod{2^D+1}\). After \(2D-1\) zeros the rounded label \(2^{2D-1}Q+1\) vanishes modulo \(2^D+1\), contradicting [Saffron](../saffron/README.md) at a prime factor. If \(z\le r\), the divisibility condition on \(W\) therefore holds for \(Q\) with length \(z\).
4. [Shrink](KolkwitziaShrink.lean) combines this lift with [27 orders](../juncus/JuncusOrders.lean) giving \(T\mid c\). The largest power of two at most \(w\) exceeds \(w/2\) and \(T/4\) is odd. Thus \(Tw<8c\).
5. [Descent](KolkwitziaDescent.lean) starts each low run of length \(r\) with at least \(Jr\) bits available and \(Fr\) preceding zeros. If the next high run has \(c\ge Fr\), both flanks are long enough for the [general period test](../juncus/JuncusGap.lean), giving the conclusion. Otherwise another low run exists and \(Tw<8c\) forces \(100z<r\) and \(Fz\le c\). At least \(Jz\) bits remain. Strong induction now applies to \(z\).

[Interval](KolkwitziaInterval.lean) translates \(Jr\le a-1260\) using \(2a+t+11\le s\) and \(t\ge3\). The proof uses only prefixes at depths below \(a\).

[Integer checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
