# After Poppy | Extend the digit restriction or prove uniqueness at a fixed exponent

## Current result and gap

[PoppyGlobal](PoppyGlobal.lean) proves the zero-density bound in the range 3e ≤ 6j+17s+36. Here s = ⌊log₂ e⌋. The count holds for arbitrary prime factorizations of e. It uses no restriction on a large prime factor, which was the original plan in [Orchid](../orchid/NEXT.md). The common framework is effective while the height of the exceptional digit block grows at most logarithmically in e. Gardenia and Iris still permit much longer blocks on the lower side. Counting does not prove the pointwise bound.

The following are proof plans. Only the arithmetic for the proposed weight array has been tested.

## First priority from Astra

Aim for e ≤ 2j+6s+12 with at most P exceptional pairs up to N satisfying

    P^36 ≤ 2^1080 N^35.

Retain [PoppyRecord](PoppyRecord.lean) and its uniqueness theorem unchanged. Strengthen the admissible path from Edelweiss by adding 17 to 7, 11 and 13. Each real child x in [edel_chain](../edelweiss/EdelPath.lean) is either 1 or a prime that is 1 modulo 3, so it cannot be 17. The new path must retain the child condition under virtual steps as in edel_strip. Set L = 17017, z = (p+1) mod L. The two transitions are

    F(z) = (8509z + 1) mod L,    G(z) = 7445z mod L.

The multipliers invert 2 and 16 modulo L. Check that unit states satisfy

    w_z ≥ 5,    40⁴ w_z ≥ 40³·33 w_F(z) + 33⁴ w_G(z).

[The Python check](next_weights.py) found 11,520 unit rows. The fixed point first repeated at zero-based iteration 531, with maximum 335 and sum 776057. It verified the inequalities, nonunit zeros and round trip of the 153,151-bit packed integer. Run `python3 -B next_weights.py --packed` for the numeral. This is exploratory evidence. A Lean kernel certificate is required for the inequalities and the sum. Follow [EdelTable](../edelweiss/EdelTable.lean), using 9-bit entries and mod 512. If needed divide checks into 17 chunks of 1001 rows to keep reductions bounded. Use scratch for logs until a stage passes. Retain the source numeral or an equivalent reproducible certificate and check the theorem reports.

After proving 33^k |words_k| ≤ 776057 · 40^k, adapt [PoppyStrip](PoppyStrip.lean) and [PoppyWords](PoppyWords.lean). The shift still needs only five choices and four extra bits. The previous count converts using

    5·776057·40⁴ ≤ 2²³·33⁴,    8·33+40 ≤ 8·40.

Two cumulative sums and one bit give 33^T P ≤ 2^30 · 40^T. For t = ⌊log₂ N⌋, A = ⌊5t/2⌋ and T = t+A, the window implies m ≤ s+A. Use 40^18 ≤ 2^5·33^18 and 2T ≤ 7t to get the target. The existing `poppyPairs`, `poppy_mem`, `poppy_band`, `poppy_injective` and `poppy_outside` are independent of the digit alphabet. Keep their definitions.

## Independent pointwise direction

For a fixed e, try to show that at most one divisor d can fail, even across different Data witnesses, and that d² cannot divide 2^e+1. For two exceptional divisors d,f, put J = j+k for their two widths and H the smaller height. They are prime by Camellia. Each deficit divided by its power of two is at most 2/2^H by lantana_near. Thus the relative deficit of df from 2^J is at most 4/2^H. Gardenia and Nerine make H much larger than |e−J|. If J>e the product exceeds 2^e+1. Otherwise put t=e−J and prove

    2^t df < 2^e+1 < (2^t+1) df.

Either case excludes divisibility of 2^e+1 by df, including d=f when testing multiplicity. For distinct primes, divisibility would follow from coprimality. A stronger plan for arbitrary pairs of free divisors would need separate deficit and residue estimates. The pointwise direction is unproved here.
