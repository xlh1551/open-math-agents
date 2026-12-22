# Distance from powers of two on the upper side

The arithmetic statements in this package are independent of the forest. The application to Erdős 1052 remains conditional. The direct distance result is in **LindenDistance.lean**, the quantitative divisor theorem in **LindenDivisor.lean** and the main arithmetic improvement in **LindenGap.lean**.

## The divisor result

Write e for the exponent of 2 in n. Fix the project’s cost bound k and assume `anchorData k n S` and the negation of `BirchAlternative k`. There is a threshold b depending only on k. For e ≥ b, let d be any divisor of 2^e + 1 with 1 < d < 2^e + 1. For every c with 2c > e, set s = ⌊log₂ e⌋. Then for every natural M with

    s ≥ 2^4382 (M + 1)^15,

we have

    |d − 2^c| > M · s · 2^⌊c/2⌋.

For each fixed M the condition on s eventually holds. Thus the distance divided by s · 2^⌊c/2⌋ exceeds any fixed multiple, uniformly over all such d and c. The constants make this an asymptotic result.

The stronger squared estimate, for natural s and L, is

    2^s ≤ e,    2^8733 (2L + 2)^15 ≤ s^32
    ⟹    (d − 2^c)^2 > L · 2^c.

Taking s = ⌊log₂ e⌋ allows L to grow on the scale of (log₂ e)^(32/15). The displayed finite inequalities are Lean theorems. The growth description interprets those inequalities.

### Which assumptions are used

* `linden_divisor` and `linden_log_distance` use the explicit arithmetic hypothesis `IvyInput e`.
* `linden_forest` supplies this input and the squared estimate from seven statements about the original forest, treated as hypotheses over abstract forest parameters. They are `yew_uniform`, `larch_linear`, `oak_pair`, `willow_forbid`, `willow_member`, `willow_step` and `fir_phase`. See IvyInput.lean for the transfer and the Ivy README for the digit rule.
* This portable replay checks how those statements are used. The original proofs of the seven statements were checked earlier and are outside this build. A general cost bound and exclusion of the Birch alternative remain open. The estimate concerns only 2c > e.

## Arithmetic theorem

Suppose q ≥ 9 and 2^u (f − 2^a)^2 + 1 = f q, with all variables natural. Assume f has no binary block 010 when leading zeroes are allowed, and f − 1 can be built from zero by appending 0 or 1111. Then

    u < 2^264 r     for every r > 0 with q dividing 2^r − 1,
    u^32 < 2^8701 q^15.

These statements need no primality assumption. The second follows from the first using the short return time proved in Ivy.

## Why two sets of matching blocks suffice

Write 2^r = 1 + qt and N = q³. Assume for contradiction that u ≥ 2^264 r. At each position read a 256-bit block of f. The number of possible blocks is at most 2^124 by the Ivy recurrence. The proof uses counting, with no enumeration of the blocks.

1. Among 2^126 consecutive samples spaced r bits apart, find equal blocks at i and i+k, and another equal pair at i+p and i+k+p. The four associated remainders modulo N give two sums X and Y with

       Y ≡ X + q² k p t² z  (mod N),    2^255 |Y − X| < N.

   Here z is the first remainder. If X = Y, cancellation gives q dividing k p t². Then `ivy_gap` gives u < 1040 r k p, contradicting the assumed length.
2. Otherwise choose w ≤ 3r so that multiplying |Y − X| by 2^w puts it in the interval [N/2^255, N/2^254). Shift the starting bit by w. Arrange a second set of samples in a square grid with index increments k and p. Two rows have the same pair of columns with equal blocks within each row. This follows from the count of equal pairs per row and the pigeonhole principle.
3. If A and B are the two positive grid spacings, their product is at most 2^252. The mixed difference of the new corner sums is congruent to 2^w A B times the first difference modulo N. Its absolute value is strictly below N/2^255. The scaled first difference has absolute value at least N/2^255 and strictly below N/4. They cannot be congruent. The Lean proof handles either sign using addition and natural number distance.

## Independent replay

Extract the combined archive. Put Lean 4.33.1 on PATH and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on LEAN_PATH. Set TMPDIR to a location with space for temporary objects. From the extracted root run

```bash
bash ember-next/linden/verify-all.sh
```

This checks the source manifests, rebuilds the 52 modules in a fresh directory, compares all 182 theorem reports against the archived output and checks the reported axioms. The allowed axioms are propext, Classical.choice and Quot.sound. The combined package contains all Lean source files needed beyond Mathlib. The separate Linden supplement requires the adjacent aspen-portable, beech, holly and ivy folders.
