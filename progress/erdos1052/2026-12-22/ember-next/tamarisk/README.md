# A necessary phase for a short residue

Suppose the [lower-side hypotheses](../sweetpea/README.md) hold. Set \(D=2^j-d\), so \(dq=1+2^uD^2\). Suppose \(u<2w\), \(w\le u\), \(0<A\le 2^p\) and \(d\equiv\pm A\pmod{2^w}\). Then

\[
4p+g\le u\quad\Longrightarrow\quad j\equiv1\pmod4.
\]

[TamariskPhase.lean](TamariskPhase.lean) states the result for an exceptional exponent. Sweetpea already excludes the negative residue in this range.

## Proof for the positive residue

Write \(d-A=2^n X\) with \(X\) odd, and put \(v=2n-u>0\). The bound on \(q\) and \(4p+g\le u\) give \(0\le L=A^2q-2A<2^u\). Expanding the square yields

\[
d(d+L)=(d-A)^2+2^u A^2 D^2.
\]

Since \(d\) is odd, there is an integer \(Y\) with \(d+L=2^uY\) and \(dY=A^2D^2+2^vX^2\). This makes \(Y\) odd. Also \(Y-1=\lfloor(d-1)/2^u\rfloor\), and the zero at bit \(u\) preserves the condition that every run of ones has length divisible by four. [TamariskLabel.lean](TamariskLabel.lean) records the data needed for further digit arguments.

Every legal word is divisible by 15. Applying this to \(d-1,Y-1\) and the isolated low block \(A-1\) gives \(d\equiv Y\equiv A\equiv1\pmod{15}\). Hence \(q\equiv1+2^u\pmod{15}\) and \(D^2\equiv1\pmod{15}\). Of the four phases of \(2^j\), only \(j\equiv1\pmod4\) works.

## Checks

The six Lean modules report ten theorems. The two replays use prebuilt dependencies. Run check.py with Python 3 for an independent test of the shifted identities and the modulus-15 calculation. See the [guide](INDEX.md) for the full sequence. The height conjecture remains open.
