# Small rational residues of the lower quotient

For a [lower height failure](INDEX.md), write \(u=e-2j=2w+t\), \(g=e+4-4h\), and \(dq=1+2^u(2^j-d)^2\). If
\[
 Pq\equiv\delta\bmod2^w,\qquad P,\delta\in\mathbb Z,\quad P\text{ odd},\quad |P|,|\delta|\le2^L,
\]
then [queenflower_signed](QueenflowerSigned.lean) gives
\[
 324\left\lfloor\log_2 S\right\rfloor\le16888+295(L+5),
 \qquad S=\left\lfloor\frac{w}{g+t+1}\right\rfloor .
\]
Use Lean's convention that the integer logarithm at zero is zero. Both signs of each integer are allowed, and no coprimality between them is required. For [prime exponents](QueenflowerPrime.lean), one may replace \(q\) by [\(3-ek\)](QueenflowerMultiplier.lean) with \(k\) the multiplier in the prime equation.

For example, along any sequence of failures with bounded \(g+t\) and increasing \(w\), no fixed pair \(P,\delta\) can keep representing \(q\) modulo \(2^w\). The theorem does not guarantee an adequately small pair for an arbitrary candidate.

## Removing the common factors

If \(w>0\) then \(q\) and \(\delta\) are odd. Reverse both signs if necessary to obtain \(Pq\equiv Q\bmod2^w\) with \(Q>0\). [Induct on \(Q\)](QueenflowerLower.lean). Each odd common prime can be cancelled without reducing precision. This decreases \(Q\) while preserving both size bounds.

If \(Q=1\), multiply the congruence by \(d\) to get \(d\equiv P\bmod2^w\). Apply [Mimosa](../mimosa/README.md) if \(P>0\), or [Petunia](../petunia/README.md) if \(P<0\). Either gives \(w\le4L+2(g+t+1)\), which [suffices](QueenflowerUnit.lean) for the short case of the word count.

## Two word counts

For \(Q>1\) coprime to \(P\), set \(a=L+5,\ H=2(g+t+1),\ R=2^{aH-1}\). Write \(Pq=Q+\alpha2^w\). The [coefficient estimate](QueenflowerCoefficient.lean) uses \(|P|q\le2^{a-2+m}\), where \(2m=u+g\). Thus \(|\alpha|\le R\) and \(|P^2 2^t|\le R^4\).

Use the [first word count](QueenflowerWindows.lean) at length \(a-2\) for \(Qd\equiv P\bmod2^w\). It yields a period \(\ell\le Q\) with \(H\ell\le w\) unless the desired count already holds. The area bound ensures \(2\ell w\le j\). Any prime dividing \(Q\) avoids \(P\), so the [Osmanthus expansion](../osmanthus/OsmanthusExpansion.lean) applies with the enlarged coefficient bounds. The [second count](QueenflowerCharge.lean) then follows the argument of [Starwort](../starwort/README.md) at the same word lengths. This preserves the logarithmic bound for rational residues.

## Verification

Eight local Lean 4.33.1 modules give 12 theorem reports. For a portable replay extract the Xeranthemum base and the latest additions, then run `bash ember-next/queenflower/verify-all.sh` with [the pinned dependencies](../camellia/README.md). [Independent arithmetic checks](check.py) cover 102,336 signed synthetic rows, including 57,920 common-factor cancellations and 35,616 cases reducing to \(Q=1\). The checks test arithmetic identities without assuming the synthetic data satisfy the height hypotheses.
