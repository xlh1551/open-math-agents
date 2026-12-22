# A bound from repeated binary blocks

For natural numbers q ≥ 9, u, f, a, suppose

    2^u (f − 2^a)^2 + 1 = f q

and suppose f has no binary block 010, allowing leading zeroes. The exact test is in `HollyAvoid`. The following conclusions hold without primality or forest hypotheses.

* For every r > 0 with q² dividing 2^r − 1, **u < 1040 r**. If only q divides 2^r − 1, **u < 1040 r q**. See `holly_gap` and `holly_first`.
* For every natural t with q ≤ 8^t, **u < 1040 · 7^t · q**. See `holly_sparse`. Taking the smallest such t gives growth at most a constant times q^(1 + log₈ 7). This growth rate is an interpretation of the finite inequality.

## Why repeated blocks help

For m with 2^m ≥ q, take an m-bit block w of f starting at bit i > 0, with i + m ≤ u. The equation implies qf ≡ 1 modulo 2^(i+m). By `holly_read`, there is a z with

    q w ≤ 2^m z < q (w+1),     1 + 2^(i+m) z ≡ 0 modulo q.

The interval has room for only one such z. Thus equal blocks at i < j give q dividing 2^(j−i) − 1. In particular, if the blocks at positions 1 through |V| + 1 all belong to a finite set V and fit in the first u bits, `holly_complexity` gives a positive r ≤ |V| with q dividing 2^r − 1.

For m = 3t, each of the t disjoint triples in the block has at most seven choices. Consequently at most 7^t blocks occur. If the available prefix is too short to force repetition, its length already satisfies the claimed bound.

## Consequence for Erdős 1052

Write e for the exponent of 2 in n. Fix the forest cost cap k. Assume `anchorData k n S` and the negation of `BirchAlternative k`. For all sufficiently large e, take any natural L, put X = 2L + 2 and choose t with X ≤ 8^t. If

    e ≥ 2^min(1029 X², 1041 · 7^t · X),

then every proper divisor d > 1 of 2^e + 1 and every natural c with 2c > e satisfy

    L · 2^c < (d − 2^c)^2.

The remaining threshold depends on k and is independent of L and t. The minimum retains the earlier Beech estimate when it is smaller. See `holly_best` in HollyDivisor.lean. The theorem `holly_forest` derives this application from the same four earlier theorem statements used in AspenForest.lean. The portable package makes them explicit hypotheses over abstract forest parameters. It checks the implication without rebuilding the original forest development. Both the general cost bound and exclusion of the Birch alternative remain open.

## Verification

With Lean 4.33.1 on PATH and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on LEAN_PATH, run the following from the extracted combined package.

```bash
bash ember-next/holly/verify-all.sh
```

The script verifies the manifests and recompiles all 27 modules in a fresh temporary directory. It compares the 115 theorem reports with the archived logs and checks their axiom lists. Set TMPDIR to a directory with room for the temporary build. The separate Holly supplement requires the adjacent aspen-portable and beech folders included in the combined package.
