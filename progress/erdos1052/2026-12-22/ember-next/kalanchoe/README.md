# The recurrence modulo 15

Assume \(u\) is odd. Write \(j=nu+w\), \(0\le w<u\). For each of the eight pairs \((j\bmod4,u\bmod4)\) use the recurrence
\[
 X_0=2^j-1,\quad Y_0=-1,\quad q=1+2^u X_0^2,\qquad
 (X_{i+1},Y_{i+1})=(2^{-u}(qX_i-Y_i),X_i)
\]
modulo 15. At the terminal step let \(z=2^{-w}(qX_n-Y_n)\).

[The table](KalanchoeTable.lean) stores 24 pairs per initial state in base 256, one byte \(16X+Y\) per pair. Lean checks each initial state and every transition including the return after 24 steps, using kernel reduction. [The step theorem](KalanchoeStep.lean) connects an integer recurrence to these residues.

For the left orientation take \(a=X_n,b=z,m=w\). On the right take \(a=z,b=X_n,m=u-w\). Use \(T=2^{-m}(1+ab)\) modulo 15. [The phase check](KalanchoeRows.lean) tests \(Ta^2\equiv1\pmod{15}\) for both orientations. [The result](KalanchoeTest.lean) rules out the left orientation. On the right it requires \(j\equiv3\pmod4,\ n\equiv5\pmod6\) and
\[
                      (m\bmod4,T\bmod15)\in\{(3,4),(1,1)\}.
\]

These are conditional statements about the recurrence. Applying them to a failure requires carrying the same terminal coordinates through the actual descent. [Independent enumeration](check.py) uses modular inverses and finds eight surviving rows among 384. See [portable](fresh.log) and [original](original.log) replays.
