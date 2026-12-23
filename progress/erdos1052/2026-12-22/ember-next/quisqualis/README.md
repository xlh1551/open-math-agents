# Bounding the difference from 2 by forced binary digits

[**qis_width**](QuisqualisBound.lean) applies to the [restricted five-prime case](../camellia/README.md). Let \(e=\nu_2(n)\), \(j=\operatorname{bayWidth}(d)\) and \(h=\operatorname{bayHeight}(d)\). Suppose \(e<2j\) and \(4h+\lfloor\log_2 e\rfloor>e+15\). Set
\[
 \delta=2e-4h-2j,\quad t=\delta/2+3,\quad
 k=4\left\lfloor(\delta+16)/8\right\rfloor+1,\quad
 \beta=(2^j-d)/2^{j-h}.
\]
Then
\[
 \boxed{\delta\ge44,\qquad 1+2^{-k}\le\beta<2-2^{-a}.}
\]
Here \(a\) is the smallest of the four entries below.

| Exponent | Reason |
|---|---|
| \(t-11\) | [Pavonia](../pavonia/README.md) |
| \(\max(t-25,\lfloor(t+10)/2\rfloor)\) | 11 forced zeros and modulus 2,145 |
| \(\max(t-48,\lfloor(t+16)/2\rfloor)\) | 17 forced zeros and modulus 40,755 |
| \(\max(t-53,\lfloor(t+26)/2\rfloor)\) | 27 forced zeros and modulus 1,181,895 |

This strengthens the uniform upper estimate starting at \(t=33\). For \(t\ge131\), the distance from 2 is strictly greater than \(2^{53-t}\), improving the previous lower bound on that distance by a factor of \(2^{42}\). [Olearia](../olearia/README.md) and [Malva](../malva/README.md) supply the gap and left endpoint. The stronger conditional estimate in [pav_strong](../pavonia/PavoniaBound.lean) remains available outside its exceptional phases. The interior interval, the possibility of gap 44, the general height inequality and Erdős 1052 remain open.

## Why a long initial string of ones is impossible

Write \(p_i=\lfloor2^i\beta\rfloor\), \(c_i=2^{i+1}-1-p_i\), \(m=2j-e+t-1\), \(n_i=\lfloor(q-1)/2^{m-i}\rfloor\) and \(y_i=\lfloor(d-1)/2^{m-i}\rfloor\), with \(q\) as in the upper failure record. At a proposed depth \(a\) assume \(c_a=0\), where \(\lfloor t/2\rfloor\le a<t\). Put \(K=2a+2\).

1. [Doubling](QuisqualisDouble.lean). The equality \(n_t+c_t=2^t\) holds by Pavonia. Through depth \(\min(K,m)\) each next sum is at most twice the previous sum, and both appended bits are nonnegative. They are therefore zero. The same bit is copied into \(y_i\). All three values double at every step.
2. [Endpoint](QuisqualisEndpoint.lean). The error estimate in Urena gives \(2^{m+2}q\le(p_m+1)^2\). If \(m\le K\), then \(c_m^2<2^{m+2}\), so expanding the square gives \(q+c_m\le2^m\). Doubling gives \(q-1+c_m=2^m\), a contradiction. Hence \(K<m\).
3. [Residues](QuisqualisResidue.lean) and [factor](QuisqualisFactor.lean). If \(t+11\le K\), both \(c_t\) and \(y_t\) are divisible by 143. The shift identity forces \(f\equiv3\cdot2^{t-1}\pmod{143}\), where \(df=2^e+1\). Also \(c_t>0\), and the transition modulo 15 gives \(2145\mid c_t\).
4. [Additional primes](QuisqualisPrime.lean). For any odd prime \(p\) with primitive root 2, \(8p\le e\) and \(p-2\le\min(a,K-t)\), apply the zero-string lemma to two prefixes of \(d-1\). Their values follow from \(Z_i=\lfloor(d-1)/2^{j-h-i}\rfloor=2^i(2^h-2)+c_i\). Thus \(p\) divides \(2^h-2,c_t,y_t\) and cannot divide \(c_i+1\) for \(i\le m\). In particular 19 and 29 extend the modulus.
5. [Search](QuisqualisSearch.lean), [interval test](QuisqualisWalk.lean) and [depth checks](QuisqualisDepth.lean). Each prefix satisfies \(c_i\bmod15\in\{0,1,3,7\}\). The first test excludes divisibility of \(c_i+1\) by 7 and 31. The longer tests also exclude 11, 13 and 19. With \(r\) steps left from a value \(c\), discard the interval \([2^rc,2^r(c+1))\) if it contains no multiple of the required modulus. The Lean kernel checks that no positive multiple is reached within the respective lengths. [Exclusion](QuisqualisExclude.lean) applies the tests at the required depths, using earlier zero prefixes as needed.

The [independent arithmetic check](check.py) compares each search with and without interval pruning. Its first hits one bit later only pass the finite tests. They do not establish the existence of a counterexample.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
