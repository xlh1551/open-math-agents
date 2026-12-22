# A cubic bound at the first failed divisibility test

Let \(b_i=\texttt{ulmusCoeff}\ \alpha\ (\beta Q)\ \gamma\ i\). For odd \(Q\) and positive \(n,\Lambda\), suppose \(P,\gamma\) are units at all primes of \(Q\) and \(Q^{i+1}\mid\Lambda P b_i\) for every \(i<n\). Then
\[
Q^{n+1}\mid\Lambda^3 .
\]
There is no coprimality assumption on \(\alpha\). For each prime of \(Q\), [RedbudThird](RedbudThird.lean) finds a coefficient prime to it between \(M=\lfloor(n-1)/2\rfloor\) and \(2M\). Here \(2M<n\) and \(3(M+1)\ge n+1\). Comparing prime exponents proves [the bound](RedbudCube.lean). The case \(Q=\Lambda=\alpha=3,\ P=1,\ \beta=0,\ \gamma=2,\ n=2\) [requires the cube](RedbudExample.lean). The first three coefficients are \(1,-3,11\).

[RedbudExpansion](RedbudExpansion.lean) applies the bound to the rational expansion with \(\Lambda=2^\ell-1\). It yields a reduced denominator \(D\mid Q^{n+1}\) and a signed numerator \(\xi\) for the inverse congruence.

## Short returns of differences

At shifts \(a+\ell i\), write \(z_i\) for the Primrose states. Then \(\delta_i=(\Lambda z_{i+1})\bmod D\) satisfies
\[
\delta_i+i\Lambda^2 z_0\equiv\delta_0\pmod D.
\]
Indeed the shift multiplies by \(1+\Lambda\) in the reverse direction, and \(D\mid\Lambda^3\) makes \(\Lambda^2z_i\) constant modulo \(D\). A return at positive \(h\) implies \(D\mid\Lambda(2^{\ell h}-1)\) by cancellation of the coprime state. Thus \(D\mid(2^{\ell h}-1)^2\). Under the hypotheses of [RedbudSequence](RedbudSequence.lean), [the square bound](RedbudReturn.lean) rules out all returns through 8192 when \(J\ge a+226\cdot8192\ell+3\).

This leaves the case of a long progression of differences. The cubic bound alone does not resolve the height inequality.

Run `python3 -B check.py` for independent sample checks of coefficients and modular differences. `modules.txt` gives Lean replay order. See [the proof guide](INDEX.md) for the surrounding argument.
