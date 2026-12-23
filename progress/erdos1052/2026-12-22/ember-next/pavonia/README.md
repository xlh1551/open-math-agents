# A two-sided bound on the normalized difference

[**pav_width**](PavoniaBound.lean) applies to the [restricted five-prime case](../camellia/README.md). Let \(e=\nu_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\). Suppose \(e<2j\) and \(4h+\lfloor\log_2 e\rfloor>e+15\). Put

\[
 \delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad
 \beta=\frac{2^j-d}{2^{j-h}},\qquad k=4\left\lfloor\frac{\delta+16}{8}\right\rfloor+1 .
\]

Then

\[
 \boxed{\delta\ge44,\qquad 1+2^{-k}\le\beta<2-2^{-(t-11)}.}
\]

[Olearia](../olearia/README.md) supplies the gap bound and [Malva](../malva/README.md) the lower bound on \(\beta\). The new strict upper bound applies for all remaining \(t\). At \(\delta=44\) this gives \(1+2^{-29}\le\beta<2-2^{-14}\).

With \(u=2j-e\), the stronger estimate from [**pav_strong**](PavoniaBound.lean) is

\[
 \beta < 2-2^{-\lfloor t/2\rfloor}
\]

unless **all three** conditions hold.

* \(h\equiv1\pmod{60}\).
* \(u\equiv1\pmod4\).
* \((t\bmod4,e\bmod4)\) equals \((1,1)\) or \((0,3)\).

The stronger statement uses the auxiliary record supplied by the upper failure. Both estimates leave an interior interval. Whether gap 44 occurs, the general height estimate and Erdős 1052 remain open.

## Proof

For a depth \(i\) let \(p_i=\lfloor 2^i\beta\rfloor\) and \(c_i=2^{i+1}-1-p_i\). Set \(m=u+t-1\), \(b_i=\lfloor(q-1)/2^{m-i}\rfloor\) and \(y_i=\lfloor(d-1)/2^{m-i}\rfloor\). The proof rules out \(c_a=0\). Since \(\beta<2\), ruling this out is equivalent to the desired strict upper bound.

1. [Prefix](PavoniaPrefix.lean) shows that the \(c_i\) append binary digits, and their residues modulo 15 belong to \(R=\{0,1,3,7\}\) for \(2\le i\le m\). Assume \(c_a=0\) with \(\lfloor t/2\rfloor\le a\le t-1\). Every earlier complement is zero. In particular the four high-prefix tests at depths 3, 4, 11 and 12 force \(h\equiv1\pmod{60}\).
2. [Round](PavoniaRound.lean) uses \(c_i<2^{i-a}\) and the inequalities for the squares of \(p_i\) and \(p_i+1\). At depths \(t\) and \(t+1\) when available, \(c_i^2\le2^{i+2}\), so \(b_i+c_i\) equals \(2^i-1\) or \(2^i\). From depth \(t-1\) onward, \(y_i\) and \(b_i\) append the same bit.
3. [Carry](PavoniaCarry.lean) uses the shifted quotient identity at \(t-1\) and the residues of \(y_i,c_i\) modulo 3 to force \(b_t+c_t=2^t\). Thus \(c_t>0\). If \(m>t\), both next bits must be zero. If \(m=t\), then \(b_t=q-1\) is even, so \(c_t\) is even too. In either case there is a positive even complement at depth \(t\) or \(t+1\). Also \(c_t\equiv y_t\equiv0\pmod{15}\), giving \(3\cdot2^t\equiv 2^{(e\bmod4)+1}+2\pmod{15}\). This forces the other two exceptional conditions.
4. [Bound](PavoniaBound.lean) takes \(a=t-11\). Since \(h\equiv1\pmod{60}\), neither 7 nor 31 can divide \(c_i+1\). Starting at zero, the mod-15 digit test and these two exclusions prevent a positive even complement within 12 further bits. This contradicts step 3. For the stronger statement take \(a=\lfloor t/2\rfloor\) and apply the necessary residue conditions directly.

The [independent integer check](check.py) enumerates the four high-prefix tests, the residue transitions and the 12-bit search. The unbounded argument is in Lean.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
