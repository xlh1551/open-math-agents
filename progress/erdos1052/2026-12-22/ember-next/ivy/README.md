# A sublinear estimate from the prime path

## Arithmetic theorem

Let q, f, u, a be natural numbers with q ≥ 9 and

    2^u (f − 2^a)^2 + 1 = f q.

Suppose the binary expansion of f contains no 010, allowing leading zeroes. Also suppose the binary expansion of f − 1 can be formed from the empty string by appending 0 or 1111 repeatedly, allowing leading zeroes. Then

    u^16 < 2^4477 q^15.

See `ivy_sublinear` in IvyGap.lean. Primality of q is unnecessary. The extra assumption on f − 1 is essential to the present proof. The weaker results in Holly require only the exclusion of 010.

## Consequence for Erdős 1052

Fix a forest cost bound k and assume the negation of `BirchAlternative k`. Let e be the exponent of 2 in n with `anchorData k n S`. There is a threshold depending on k such that for e above that threshold, for every natural s and L satisfying

    2^s ≤ e,     2^4493 (2L + 2)^15 ≤ s^16,

every divisor 1 < d < 2^e + 1 of 2^e + 1 satisfies

    (d − 2^c)^2 > L · 2^c     for all c with 2c > e.

See `ivy_forest` in IvyDivisor.lean. Taking s = ⌊log₂ e⌋ allows L to grow on the scale of (log₂ e)^(16/15). This interpretation is asymptotic. The explicit constant is very large. Other bounds in this collection remain useful for smaller values.

The portable proof treats seven previously checked results as hypotheses. The four from Aspen are `yew_uniform`, `larch_linear`, `oak_pair` and `willow_forbid`. The other three are `willow_member`, `willow_step` and `fir_phase`. In IvyInput.lean, `ivy_input` checks how they supply the arithmetic assumptions over abstract forest parameters. In the case 100q < e and q ≤ 2^u, the equation gives the required smallness condition. Consecutive vertices satisfy p + 1 = 2^v x with p and x both 1 modulo 5, so v is 1 modulo 4. Each step appends a multiple of four ones and then a zero to x − 1. This proves the extra digit assumption by descent. The package does not rebuild the earlier forest. A uniform cost bound and exclusion of the Birch alternative remain open.

## How the estimate works

1. Count possible m-bit words. An arbitrary starting offset needs at most three padding bits. The two choices of the last block give the count recurrence B(m+4) ≤ B(m+3) + B(m). For the resulting set V of words, |V|^32 ≤ 2^128 (2^m)^15.
2. Apply Holly to repeated words. Set m(x) = ⌈log₂(2x)⌉ and D(x) = 2^(6 + ⌈15m(x)/32⌉). We have D(x)^32 ≤ 2^253 x^15 for x > 0. A long enough prefix gives a positive r ≤ D(q) with 2^r = 1 + qt.
3. Let b be the least positive integer with q dividing b t². Reading D(b) blocks of width m(b) at intervals of r bits gives equal pairs at indices i, i+k and i+p, i+p+k. The second-order term of the expansion modulo q³ survives in their mixed difference. Multiplication by b kills this term modulo q³. The equal blocks make the absolute difference after multiplication strictly less than q³, forcing exact equality. Thus q divides k p t² and b ≤ D(b)². Raising this inequality to the sixteenth power gives b ≤ 2^253.
4. Use the exponent rb to make the orbit linear. If the length is insufficient for that argument, the length bound already gives the result. All estimates use natural numbers.

## Verification

With Lean 4.33.1 on PATH and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on LEAN_PATH, run from the extracted combined package.

```bash
bash ember-next/ivy/verify-all.sh
```

The script verifies checksums, builds the 41 modules in order in fresh scratch space and compares all 157 reports with the archived logs. The allowed axioms are propext, Classical.choice and Quot.sound. Set TMPDIR to choose the scratch location. The separate Ivy supplement needs the adjacent aspen-portable, beech and holly folders.
