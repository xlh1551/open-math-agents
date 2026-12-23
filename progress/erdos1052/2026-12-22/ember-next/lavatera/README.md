# The upper gap is at least 24

[**lav_width**](LavateraTable.lean) assumes the [restricted five-prime hypotheses](../camellia/README.md), with \(e=\nu_2(n)\), \(j\) the bit length of \(d\), and \(h=\text{bayHeight}(d)\). It proves
\[
 e<2j,\qquad e+15<4h+\lfloor\log_2 e\rfloor
 \quad\Longrightarrow\quad
 \boxed{\,4h+2j+24\le 2e\,}.
\]

This closes the five gaps \(0,8,10,16,18\) left below 24 by earlier bounds. The proof uses finite congruence tests. It requires no theorem about the distribution of primes with primitive root 2. The endpoint 24 and larger gaps, the general height bound and Erdős 1052 remain open.

## Why two suffixes suffice

Assume the gap is below 24. As in [Ilex](../ilex/IlexBound.lean), [Hebe](../hebe/HebeLift.lean) supplies a record with \(df=2^e+1\). Write
\[
 Y=\lfloor(d-1)/2^u\rfloor,\qquad N=2^{t-3},\qquad E=e\bmod60.
\]
Here \(u=2j-e\), \(2e-4h-2j=2t-6\) and \(e\equiv1\pmod6\).

[Phase](LavateraPhase.lean) uses the zeros below \(Y\) to show \(143\mid Y\). The shift identity gives \(Y+f=2^{x+1}+N\), where \(x+1=2(h-1)+3+(t-3)\). Since \(h\equiv1\pmod{1260}\) and \(2^{60}\equiv1\pmod{143}\), we obtain
\[
 f\equiv9N\pmod{143},\qquad d\cdot9N\equiv 2^E+1\pmod{143}.
\]

At each depth \(i\) through 27 set \(M=2^i\), \(A=(d-1)\bmod M\) and \(B=Y\bmod M\). [Digits](LavateraDigits.lean) and [Avoid](LavateraAvoid.lean) give four necessary tests.

* \((A+1)(M+N-B)\equiv1\pmod M\) follows from the two identities for \(f\), since \(i\le x+1,e\).
* \(A=0\) at depths through 3 since \(d\equiv1\pmod8\).
* For each \(Z=A,B\) some \(r\in\{0,1,3,7\}\) satisfies \(15\mid Z+Mr\). Both starting integers are divisible by 15 and their quotients after deleting \(i\) bits obey [the prefix rule](../nerine/NerinePrefix.lean).
* For \(p=11,13\), neither \(M-B\) nor \((M-1-A)9N+2^E+1\) is divisible by \(p\). Modulo \(p\) these expressions equal \(M(\lfloor Y/M\rfloor+1)\) and \(9NM(\lfloor(d-1)/M\rfloor+1)\). Apply [Saffron](../saffron/README.md) to each rounded prefix.

[Node](LavateraNode.lean) starts from \((0,0)\) and tests both possible next bits in each coordinate. The theorem `lav_reach` shows that a genuine failure would survive every level. [Table](LavateraTable.lean) uses Lean kernel reduction to rule out every path for all 25 combinations of \(t,E\).

| \(t\) | \(E\) in increasing order | First depth with no pairs, in the same order |
|---:|:---|:---|
| 3 | 7, 19, 31, 43, 55 | 2, 2, 2, 2, 2 |
| 7 | 7, 19, 31, 43, 55 | 1, 1, 1, 1, 1 |
| 8 | 1, 13, 25, 37, 49 | 4, 1, 17, 3, 17 |
| 11 | 7, 19, 31, 43, 55 | 25, 2, 17, 3, 27 |
| 12 | 1, 13, 25, 37, 49 | 2, 13, 19, 13, 3 |

The [independent integer check](check.py) computes \(d\bmod143\) directly and reports the depths in this table. No phase has more than six pairs at a time.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py) · [Earlier interval obstruction](../kolkwitzia/README.md)
