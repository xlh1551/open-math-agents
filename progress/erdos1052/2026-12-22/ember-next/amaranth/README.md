# A power saving for every arithmetic progression

Let \(e=E+Di\) for \(0\le i<N\), with \(E\ge0,\ D,N\ge1\), and put \(w=\lfloor\log_2N\rfloor\). Count positions with prime \(e\) having at least one witness \(d\) to a [restricted height failure](../camellia/README.md). For each witness write
\[
 j=\operatorname{bayWidth}(d),\quad h=\operatorname{bayHeight}(d),\quad
 s=\lfloor\log_2 e\rfloor,\qquad r=e-2j-s,\qquad g=e+4-4h .
\]
The failure is \(e+15<4h+s\). Under these hypotheses \(r\ge3\) and \(g+12\le s\).

## Main result

For any integer \(A\ge0\) with \(2A\le5(w+1)\), count only positions with a witness satisfying
\[
 r\le A,\qquad 3r+g\le s+2A.
\]
For this count \(P\), [amaranth_progression](AmaranthProgression.lean) proves that an absolute constant \(C\ge1\) exists such that
\[
 \boxed{P^{864}\le C N^{847}.}
\]
This is uniform in both \(E\) and \(D\). Each position counts once, even when several witnesses qualify. [amaranth_uniform](AmaranthProgression.lean) gives the density consequence in an integer form. For every fixed \(R\ge1\), all sufficiently large \(N\) satisfy \(RP<N\), uniformly in the other parameters.

Taking \(A=\lfloor5(w+1)/2\rfloor\) gives two convenient forms.

* **[Width only](AmaranthWidth.lean)**. Take any \(b\ge0\) with \(3b\le5w+6\). The same power bound holds for all prime failures with \(e\le2j+s+b\). This extends [Ylang's](../ylang/YlangLength.lean) previous condition \(3b\le2w\) for arbitrary steps. Ylang gives a stronger rate inside its smaller range.
* **[Wider range for smaller gaps](AmaranthGap.lean)**. The bound also holds when \(e\le2j+s+2w\) and \(g+w\le s+4\). This uses the same width as [Yellowwood](../yellowwood/README.md), with an extra height condition and no growth restriction on \(D\).

The constants from the proof are very large. The result bounds the proportion of positions in a progression, including composite exponents in the denominator. Individual prime failures, other widths and the full height and cost problems remain unresolved. See the [results guide](INDEX.md).

## Proof and exponents

[Zelkova](../zelkova/README.md) bounded each group of matching records by the number of divisors of one positive integer. To control the largest such count, [AmaranthGrowth](AmaranthGrowth.lean) proves
\[
 (j+1)^H\le2^{(H+4)H}2^j .
\]
Indeed \(s'=\lfloor\log_2(j+1)\rfloor\) gives \((j+1)^H\le 2^{(s'+1)H}\). If \(s'+1>H+4\), then \((s'+1)H\le(s')^2-1\le j\). In the other case \((H+4)H\) suffices.

For primes \(p\ge 2^H\), the simpler bound \(j+1\le2^j\) gives \((j+1)^H\le p^j\). There are at most \(2^H\) remaining primes. Multiplying over [the prime factors of \(M\)](AmaranthDivisors.lean) gives
\[
 \tau(M)^H\le(2^{(H+4)H})^{2^H} M,\qquad M\ge1.
\]

Take progression length \(2^v\), let \(2A\le5v\) and \(K=v+A+4\). With \(T=\max_{1\le M<2^{v+2A+2}}\tau(M)\), Zelkova gives
\[
 33^K P\le2^{52}(v+1)(A+1)T\,40^K.
\]
Raise to \(H=864\). The ratio costs \(2^{240K}\) since \(40^{864}\le33^{864}2^{240}\). The [divisor maximum](AmaranthMaximum.lean) costs at most a constant times \(2^{v+2A+2}\). For [the polynomial factor](AmaranthFactors.lean) use \((v+1)(A+1)\le3(v+1)^2\) and the growth bound with \(2H\), costing a constant times \(2^v\). The [total exponent](AmaranthDyadic.lean) is bounded by
\[
 v+(v+2A+2)+240(v+A+4)\le847v+962.
\]
Finally, round \(N\) up to \(2^{w+1}\le2N\). This allows the extra one in the bound on \(A\).

## Checks

Lean 4.33.1 checks 8 modules and 18 theorem reports using prebuilt dependencies. For the portable chain extract the complete Xeranthemum base and the archive of additions into the same folder, then use `bash ember-next/amaranth/verify-all.sh` with the [pinned dependencies](../camellia/README.md).

[check.py](check.py) compares divisor counts through 25,000 by two methods, tests the local inequalities at small powers, verifies the exact ratio inequality and checks 1,315,331 exponent cases, 877,400 width cases and 1,050,625 gap cases.
