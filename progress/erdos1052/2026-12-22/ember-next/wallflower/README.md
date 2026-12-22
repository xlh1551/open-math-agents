# A lower bound of 42 bits for the isolated word

Suppose the restricted height inequality fails with \(2j\le e\). Write \(u=e-2j\), \(g=e+4-4h\). Assume that for some \(p,w,A\),

\[
u<2w\le2u,\qquad 4p+g\le u,\qquad 0<A\le2^p,\qquad d\equiv\pm A\pmod{2^w}.
\]

[WallflowerResult.lean](WallflowerResult.lean) proves
\[
\boxed{p\ge42,\qquad A>121\cdot 2^{35}=4\,157\,528\,342\,528,\qquad u\ge181.}
\]

This applies to prime and composite exponents. The existence of a short signed residue is an additional hypothesis. Cases without one remain open.

## Why a finite search suffices

[Verbena](../verbena/README.md) gives two legal words \(z=A-1\) and \(X\) separated by zeros in \(d-1=z+2^nX\). Let \(k\) be the bit length of \(z\). It is even and at least 8. At each width from 8 to 40, [the search](WallflowerSearch.lean) uses every prime among 11, 13, 19, 29 and 37 with \(r\le k+10\). Lean checks the needed power cycles in [WallflowerPrimes.lean](WallflowerPrimes.lean).

1. Begin with the top four ones of \(z\). Append one zero or four ones until reaching \(k\) bits. Discard an intermediate value \(y\) if any eligible prime divides \(y+1\). [WallflowerReach.lean](WallflowerReach.lean) proves that every admissible \(z\) reaches a leaf. At full length require \(8\mid z\).
2. Check \(AI\equiv1\pmod{2^{64}}\) by multiplication. If this check fails, the algorithm cannot certify exclusion at that leaf.
3. Begin at the other end of \(X\), with the low four ones. Given a low block \(x\) of \(b\) bits, check divisibility of \(2^b-x\) and apply Verbena's shifted digit test. If both tests allow the block, continue with a zero or four ones. On reaching the precision limit or exhausting the recursion budget, any unresolved branch prevents a successful certificate. [WallflowerTail.lean](WallflowerTail.lean) proves this implication by induction.

The [soundness proof](WallflowerSound.lean) joins the two searches. The closed Boolean statements are reduced by the Lean kernel. All seventeen even widths through 40 are excluded. Consequently \(k\ge42\). The remaining conclusions follow from \(k\le p\), \(121\cdot 2^k<128A\) and \(4k+13\le u\).

## Verification and boundary

The ten modules have 24 theorem reports. Replays use precompiled dependencies. The independent check.py first enumerates all 47,914 full lower words of these widths with three trailing zeros. The prime restrictions leave 721 candidates. Of the 11,723 upper nodes visited, none reaches the precision limit with both tests passing.

At width 42 the Python check leaves four partial patterns, all with \(A=4\,389\,455\,464\,441\). They satisfy only the tested local conditions. Their existence gives no example of a height failure. See the [guide](INDEX.md) for the full context.

A separate diagnostic in explore.py lets the precision increase to 2k+8. In Python this also eliminates every tested branch at widths 42, 44, 46, 48 and 50. The formal endpoint here is 42.
