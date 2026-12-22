# Restrictions on both sides of a zero gap

Keep the hypotheses of [Ursinia](../ursinia/README.md). Write \(z=A-1\) and \(d-1=z+2^nX\) with \(X\) odd. Let \(k\) be the bit length of \(z\).

[VerbenaResult.lean](VerbenaResult.lean) proves the conditions in [VerbenaData.lean](VerbenaData.lean) for every such failure. In particular, \(k\ge8\) is even, \(4k+13\le u\), \(n\ge2k+8\), and both \(z,X\) are legal binary words. The zero gap separates their runs of ones.

## Two uses of each prime

Let \(p\) be an odd prime with \(p\le k+10\), \(8p\le e\), and suppose the first \(p-1\) powers of two cover all nonzero classes modulo \(p\). The [gap lemma](VerbenaAvoid.lean) gives \(p\mid X\) by applying the shift restriction from Saffron at \(k,\ldots,k+p-2\). Thus
\[
p\nmid\lfloor z/2^i\rfloor+1\quad(0\le i\le k),
\qquad
p\nmid2^b-(X\bmod 2^b)\quad(b\ge0).
\]
For the first restriction the contribution of the upper word vanishes modulo \(p\). For the second, multiply the shifted value at \(n+b\) by \(2^b\), then subtract \(X\).

## Relation between the two words

Take \(l=\nu_2(z)\). Thistle and odd \(u\) determine \(v=2\lfloor l/2\rfloor+1\). For \(x\equiv X\pmod{2^b}\) and any \(I\) with \(AI\equiv1\pmod{2^{64}}\), put \(M=\min(2k+8,b+v,64)\). Then
\[
Y-1\equiv A^3-1+2^v I x^2\pmod{2^M}.
\]
The [digit test](VerbenaDigits.lean) uses the fact that \(Y-1\) is legal. The last three bits at the high end may be the beginning of a longer run.

## Verification and exploratory search

Eight modules give nine Lean theorem reports, with precompiled dependencies. The separate Python search in check.py tries \(p=11,13,19,29,37\) when eligible. For even widths 8 through 40, it visits 721 candidate words and 11,723 nodes of the upper word with no survivors. At width 42 four partial patterns survive, all with \(A=4389455464441\). These are local digit patterns. They do not establish the existence of a failure. The Lean statements in this stage cover the necessary conditions only. See the [guide](INDEX.md) for later checks.
