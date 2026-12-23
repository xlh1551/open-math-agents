# A lower bound for the distance from the leading power of two

[**mlv_width**](MalvaBound.lean) applies to every upper-side failure of the height estimate under the [restricted five-prime hypotheses](../camellia/README.md). Let \(e=\nu_2(n)\), \(j\) be the bit length of \(d\), and \(h=\text{bayHeight}(d)\). Assume \(e<2j\) and \(4h+\lfloor\log_2 e\rfloor>e+15\). Define
\[
 \delta=2e-4h-2j,\qquad k=4\left\lfloor\frac{\delta+16}{8}\right\rfloor+1.
\]
Then
\[
 \boxed{\delta\ge24,\qquad (2^k+1)2^{j-h}\le 2^k(2^j-d).}
\]
Thus the normalized difference \((2^j-d)/2^{j-h}\) must be at least \(1+2^{-k}\). At the first possible gap, 24, this is \(1+2^{-21}\). The theorem leaves open whether the gap 24 can occur. The general height bound and Erdős 1052 also remain open.

## The argument

[Lavatera](../lavatera/README.md) gives the first inequality. Set \(t=\delta/2+3\), so \(t\ge15\). The high prefix at depth \(i\) is \(\lfloor(2^j-d)/2^{j-h-i}\rfloor\). Suppose it is exactly \(2^k\) at depth \(k\). By the residue test in [Run](MalvaRun.lean) the first departure from equality must occur at a depth congruent to 1 modulo 4. Equality must therefore persist through \(t+6\). The [scale estimate](../doronicum/DoronicumRun.lean) gives enough low bits for the next step.

* **At depth \(t+6\)** the squared bounds on the two prefixes force the low prefix of \(q-1\) to be \(2^{t+4}\). With \(u=2j-e\), \(Y=\lfloor(d-1)/2^u\rfloor\) and \(N=2^{t-3}\), this gives \(\lfloor(q-1)/2^u\rfloor=N\) and a prefix \(2^7Y\) of \(d-1\). The seven zeros force \(15\mid Y\). Reduction modulo 15 leaves only \((t\bmod4,e\bmod4)=(3,3),(0,1)\).
* **At the last exact depth \(a\)** we have \(4\mid a\), hence \(a\ge t+8\). The proof generalizes the first part of Doronicum to that condition. It gives \(60\mid a\), \(h\equiv1\pmod{60}\) and a prefix \(2^{a+2-t}Y\). At least eleven zeros give \(143\mid Y\) directly. With exactly ten zeros, avoidance at 13 leaves \(Y\equiv0,11\pmod{13}\). The latter forces \(f\equiv7\), \(d\equiv6\pmod{13}\), violating avoidance at shift 3 because \(8\mid d-1\). [Local](MalvaLocal.lean) proves the same divisibility in both cases.
* **At the two low ends** the four Lavatera tests now apply through 66 bits. [Period](MalvaPeriod.lean) replaces \(t\ge69\) by \(69+((t-69)\bmod60)\) and keeps smaller values unchanged. This preserves \(N\) modulo 143 and every \(2^i\) with \(i\le66\).
* **At depth 66** the [kernel checks](MalvaTable.lean) force the low 65 bits of \(d-1\) to be \(17361641481138401520\) on every surviving path. For each residue of \(d\) modulo 17, one of the shifts from 0 through 65 then gives a rounded prefix divisible by 17. [The terminal test](MalvaPeriod.lean) uses Saffron to exclude this.

The [independent check](check.py) computes \(d\bmod143\) and reconstructs the second suffix from the first using a modular inverse. Of the 290 combinations of the representative for \(t\) and \(e\bmod60\), just six reach bit 66 before the final test modulo 17.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
