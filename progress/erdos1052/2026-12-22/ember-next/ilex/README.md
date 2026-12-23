# The first change in the low binary prefix

Suppose \(n,S,d\) satisfy the [restricted five-prime hypotheses](../camellia/README.md). Write \(e=\nu_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2 e\rfloor\) and \(\delta=2e-4h-2j\).

[**ile_width**](IlexBound.lean) proves that if \(e<2j\), \(4h+s>e+15\) and \(\delta<24\), then
\[
 J=132\,910\,002\,225\cdot2^{130},\qquad
 h\equiv1\pmod J,\qquad s\ge 2J+14+\delta/2 .
\]

Thus **no such failure exists for \(e<2^{2J+14}\)**. For the five gaps \(0,8,10,16,18\) from [Gaultheria](../gaultheria/README.md), the respective lower bounds on \(s\) are \(2J+14,2J+18,2J+19,2J+22,2J+23\). The proof does not bound \(e\) from above. The general height inequality and Erdős 1052 remain open.

## From the first change to the new bound

[Hebe](../hebe/README.md) gives a common description of all five cases. After the last exact high prefix at depth \(a\), let \(U_i\) and \(V_i\) denote the high and low excesses of [Doronicum](../doronicum/DoronicumRun.lean). Put \(C_i=2^i-1-U_i\). For \(i<a\), both \(C_i\) and \(V_i\) append a binary digit at each step and their sum is \(2^i-1\) or \(2^i\).

1. **Why the first run must end.** [IlexDouble](IlexDouble.lean) proves that if \(U_R=2^R-1\) and \(R<a\), then every power of two at most \(R+1\) divides both \(a\) and \(h-1\). For the step from \(D\) to \(2D\), reduce modulo \(2^D+1\). Each of \(2^a,2^{h-1}\) reduces to 1 or \(2^D\). The three pairs other than \((1,1)\) give a forbidden high label at one of \(2D-1,2D-2,D-1\). The prime factors of the modulus are small enough for [Saffron](../saffron/README.md). Combining the largest power of two with the odd part \(A=132\,910\,002\,225\) of Hebe's modulus gives \(A(R+1)<2a\).
2. **Locating the change.** [IlexSwitch](IlexSwitch.lean) shows that the low word cannot be all ones through \(a/2\), since that would force \(U_{a/2-1}\) to be all ones. Instead there is \(0<b<a/2\) with \(V_b=2^b-1\) followed by a zero. This first run satisfies \(60\mid b\), \(A b<2a\), \(b+528<a\) and \(U_{b-1}=2^{b-1}-1\).
3. **The next 528 digits.** Write \(V_{b+i}=(2^b-1)2^i+v\). The pair \((C_{b+i},v)\) starts at \((1,0)\) for \(i=1\). [IlexWalk](IlexWalk.lean) checks both possible digits on both sides at every step using the sum, the residues modulo 15 and avoidance at 11, 13, 29 and 37. At \(i=528\), every surviving pair has \(v\le1\). [IlexZeros](IlexZeros.lean) proves this check applies to the actual prefixes, giving **527 consecutive zeros** immediately after the \(b\) ones.
4. **Why 27 primes constrain \(b\).** For a tested prime \(p\), 2 has order \(p-1\) modulo \(p\). [IlexPeriod](IlexPeriod.lean) turns this order check into coverage of every nonzero residue. Apply [Ursinia](../ursinia/README.md) first to the initial low prefix \(B\) and then to \(2^{527}(2^b B+2^b-1)\). Since \(p\) is odd, this gives \(p\mid B\) and \(p\mid 2^b-1\), hence \(p-1\mid b\).
5. **Combining the restrictions.** [IlexMany](IlexMany.lean) checks the 27 primes and proves that their combined period \(T=2528760948139150268710991174144187693300\) divides \(b\). Thus \(2^{130}\le T\le b\). Step 1 with \(R=b-1\) gives \(2^{130}\mid a,h-1\). As \(A\) is odd, \(J=2^{130}A\) divides both. Now \(a\ge J\) and [IlexBound](IlexBound.lean) uses \(s\ge 2a+t+11\) with \(t=3+\delta/2\).

## Verification

The independent [integer checks](check.py) enumerate the reachable pairs, verify the 27 orders and their least common multiple, and compare the resulting constants to the Lean statements. They also test the three symbolic witnesses for \(2\le D\le99\). Lean proves the doubling step for arbitrary positive \(D\) under its stated conditions.

[Portable replay](fresh.log) · [Original replay](original.log) · [Theorem and axiom audit](audit.py)
