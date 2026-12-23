# Excluding seven more upper gaps

For the [restricted five-prime case](../camellia/README.md), write \(e=\nu_2(n)\), \(j=\operatorname{bayWidth}(d)\) and \(h=\operatorname{bayHeight}(d)\). [**ole_width**](OleariaGap.lean) proves

\[
  e<2j,\qquad 4h+\lfloor\log_2 e\rfloor>e+15
  \quad\Longrightarrow\quad
  \boxed{\delta=2e-4h-2j\ge44.}
\]

[Nemesia](../nemesia/README.md) gives \(\delta\ge30\). Since \(\delta=2t-6\), it remains to exclude \(18\le t\le24\) for this improvement. The proof leaves \(\delta=44\), the general height estimate and Erdős 1052 open.

## Sharing the leading bits

Use the two prefixes \(p,b\) from Nemesia at depth \(k\). The primality of \(h>5\) and the condition \(h\equiv1\pmod4\) leave eight possible residues modulo 60, namely \(1,13,17,29,37,41,49,53\).

The [search](OleariaSearch.lean) branches on the bits of \(p\) alone until a potential starting depth \(k=t-1\). All seven values of \(t\) share this first tree. At each starting depth, the inequalities
\[
 p^2<2^{k+2}(b+1),\quad 2^{k+2}b<(p+1)^2,\quad p<2^{k+1}
\]
leave only two possibilities for \(b\). They are \(\lfloor p^2/2^{k+2}\rfloor\) and the next integer. This follows because the difference between the two squares is less than \(2^{k+2}\). The [proof](OleariaGap.lean) then follows both prefixes for up to 95 further bits. It checks possible endpoints using the Camassia conditions and square residues modulo 17, 61 and 331. An endpoint test applies only if the word ends there. Longer words continue through the search.

## Eliminating the remaining prefixes

* At \(k=t+6\), [Malva](../malva/MalvaBound.lean) excludes \(p=2^k\).
* At \(k=t+10\), a lower prefix \(b=2048N\) forces \(15\mid Y\) and \(143\mid Y\), with \(Y=\lfloor(d-1)/2^{2j-e}\rfloor\). The [suffix checks](OleariaSuffix.lean) apply Nemesia's 82-bit test to 34 values of \(N\) and every residue of \(d\) modulo 11.
* The one remaining value, \(N=261121\), arises with \(t=19,\ e\equiv3\pmod4,\ h\equiv1\pmod{12}\). The shifted quotient identity gives \(f\equiv2^{19}+261121\equiv1\pmod{13}\). As \(e\equiv7\pmod{12}\) and \(df=2^e+1\), we have \(d\equiv12\pmod{13}\). Since \(d\) is odd, \(13\mid\lfloor(d-1)/2\rfloor+1\), contradicting [Saffron](../saffron/SaffronAvoid.lean).

The [independent integer check](check.py) lists the final depth for each height residue, in order of increasing \(t\) and then \(e\bmod4=1,3\). It reproduces all 34 ordinary quotients and the exceptional one, and uses modular inversion to recheck the suffixes.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
