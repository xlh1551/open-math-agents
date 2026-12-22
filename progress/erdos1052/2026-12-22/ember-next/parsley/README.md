# Parsley | Necessary prime factor counts for a failure

Use the [restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`. Write e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋, G = e+4−4h and u = |e−2j|. A failure means 4h+s > e+15, as recorded in `PoppyBad e d`. Factor counts include multiplicity.

## Results

[ParsleyData](ParsleyData.lean) proves **e < 9a⁴G for every divisor p > 1 of e and every a ≥ max(225,p)**. It requires no failure assumption. At a failure this gives e < 9a⁴(s−12), improving the earlier coefficient 128 for a ≥ max(256,p).

| Condition on a failure | Portable conclusion | With the project's original index classification |
|---|---|---|
| All widths | At most four prime factors when e ≥ 2⁴⁰ | At most four prime factors for all e |
| e ≤ 2j+25s | At most two prime factors when e ≥ 2³³ | Prime or a product of two primes p ≤ r with p ≥ 1777 and r ≥ 1987, for all e |

[ParsleyThree](ParsleyThree.lean) proves both portable counts as bounds on the length of `Nat.primeFactorsList`. [IndexBounds](IndexBounds.lean) uses the original project dependencies for the last column. The previous project-wide bound was five prime factors. The earlier [Tansy](../tansy/README.md) portable four-factor bound used the cutoff 2⁶⁴.

These are necessary conditions on any failure. They do not establish that one exists. The prime case, the unrestricted height inequality, cost bound and Erdős 1052 remain open.

## How the coefficient improves

Let L = 9p⌊(p+5)/4⌋, K = ⌊29a²/12⌋ and w = max(8⌊log₂ p⌋+16,120G). The height estimates give G ≥ 3. [ParsleyCoefficient](ParsleyCoefficient.lean) and [ParsleyAbsorb](ParsleyAbsorb.lean) give

    10L ≤ 23a²,    21L ≤ 20K,    K(3K+1) ≤ 18a⁴,
    20(G+15) ≤ w ≤ KG,    100(G+8) ≤ Kw.

For p < 23 the old Tansy coefficient suffices. Otherwise [Oregano](../oregano/README.md) gives e ≤ L max(8⌊log₂ p⌋+16,u+G+15). If e ≤ Kw then 2e < K(3K+1)G. If e > Kw then u > w and the same comparison gives e ≤ Ku. A single path is forced by e > 100(G+8). The upper side e < 2j would imply u ≤ G+2, so the lower side applies. The bound 2u² < (3e+u)G from Iris and Tansy's square argument give 2e < K(3K+1)G. See [ParsleyForest](ParsleyForest.lean).

## Prime factor counts

Take p to be the least prime factor and a = max(225,p). If s ≥ 40 and e ≥ p⁵ then a ≤ 9(s−12). But e < 9a⁴(s−12) ≤ (9(s−12))⁵ < 2ˢ, impossible. [ParsleyCount](ParsleyCount.lean) proves the exponential comparison by induction.

In the specified width range we have u ≤ 25s, including on the upper side. For s ≥ 32 [ParsleyWindow](ParsleyWindow.lean) gives e ≤ 62sa². If s ≥ 33 and e ≥ p³ then a ≤ 62s, whence e ≤ (62s)³ < 2ˢ. The product of k prime factors is at least pᵏ.

With the [original index classification](../sedge/FactorGrowth.lean), p ≥ 1777, so p⁵ > 2⁴⁰. If e = pr and r > 1 the least prime divisor t of r satisfies t ≥ max(p,1987). When r is composite, e ≥ 1777·1987² ≥ 2³². Now r ≥ t² and e ≤ 62sp² give t ≤ 62s. This forces s ≥ 33 since 62·32 < 1987, contradicting e ≥ p³ in the given width range.

## Reproduction

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with prebuilt dependencies through Oregano. The clean replays use prebuilt portable and original dependencies respectively. On the original path add the Parsley output directory to LEAN_PATH and run `bash check-index.sh` here. That step rebuilds FactorGrowth and IndexBounds and requires the original FiveNoFiveSmallIndexSupport dependency. Run `bash verify-all.sh` for a cumulative portable build, or set CAMELLIA_FULL_UPSTREAM=1 with all original dependencies to include the index proofs. See [Kerria](../kerria/README.md) for the partial cache overlay. The supplement contains only Parsley.

The independent `python3 -B check.py` tests 99,999 parameter choices and 4,065 values of s, including both boundary transitions. The universal inequalities are proved in Lean.
