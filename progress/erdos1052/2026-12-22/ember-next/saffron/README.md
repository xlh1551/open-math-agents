# Saffron | A prime divisor obstruction for periodic blocks

Let (e,d) be a [failure of the height estimate](../poppy/PoppyData.lean) under the [restricted five-prime assumptions](../camellia/README.md). Write h = bayHeight d. We impose no primality condition on e here.

## The path forbids small odd prime factors

For every i ≥ 0 put Y = ⌊(d−1)/2ⁱ⌋. [SaffronPath](SaffronPath.lean) proves that Y+1 is a power of two times either 1 or a node of the path. Indeed, for a node d with d+1 = 2ᵛx, at 1 ≤ i ≤ v the rounded value is 2^(v−i)x. For larger i, descend to x and continue. Every node is prime and the least one is 2ʰ−1. Thus [SaffronAvoid](SaffronAvoid.lean) gives

    p ∤ ⌊Y/2ʲ⌋+1    for all j ≥ 0 and every odd prime p < 2ʰ−1.

## An explicit bound on the precision

Let R be odd and p an odd prime below 2ʰ−1. Suppose p ∣ R, RF+1 = 2ˡ, p ∤ F and β is an integer with |β| ≤ B and p ∤ β. [SaffronObstruction](SaffronObstruction.lean) proves

    RY ≡ β modulo 2ⁿ    implies    n < l·(2pB+1)·p.

To see this, write β+RB = RN+b with 0 < b < R, p ∤ b and 0 ≤ N ≤ 2B. Set L = l·(2pB+1) and G = (2ᴸ−1)/R. Then G > 2B and G ≡ F modulo p. For each t from 1 through p set T = (2^(Lt)−1)/R. We have T ≥ G and T ≡ tG modulo p.

If n ≥ Lp, cancellation of R gives Y+B+bT ≡ N modulo 2^(Lt). Since 0 < B+bT−N ≤ 2^(Lt), [SaffronRemainder](SaffronRemainder.lean) gives the exact equality

    Y+B+bT = 2^(Lt)·(⌊Y/2^(Lt)⌋+1)+N.

The residues of bT run through every class modulo p. For one t, the left side is congruent to N. The rounded factor must then be divisible by p, contrary to the path restriction. [SaffronSweep](SaffronSweep.lean) implements the residue choice.

The condition p ∤ F is essential to this argument. The next target is to supply suitable periods for sufficiently high powers of a fixed odd denominator, then produce the congruence from the lower quadratic. This does not yet prove a width estimate for all fixed offsets or solve Erdős 1052.

## Verification

Run `python3 -B check.py` to test 69 prime paths, 860 shifts, 46 choices of period and prime, 1,488 signed trials and 31,832 blocks. These finite tests include prime chains without imposing all the forest assumptions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Rue on LEAN_PATH. Clean replays of eight modules and 15 theorem reports used prebuilt portable and original dependencies. For the cumulative portable build use `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Saffron.
