# At most nine divisor indices at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. Write uₛ for the odd part of νₛ(n) and B for the sum of the five divisor counts τ(uₛ). At index 60 the repeated bases are 11, 17, 19, 53 and 79.

The target [bst_complete](Bluestar53Complete.lean) is **B ≤ 9 at index 60**. Its companion `bst_raise` gives index at least 61 when B ≥ 10. Index 60 with B ≤ 9 remains open.

## A bound on the extra indices

Suppose B ≥ 10. Let R be the roots, H the ordinary primes at least 2¹⁰⁷, and U their union. The Angelica53 bound |R| + |H| ≥ 2B + 4 implies |U| ≥ 12. Let E count the qualifying indices beyond the five dyadic ones.

If no member of H divides q + 1 for a chosen root q, all ordinary prime divisors of q + 1 lie outside U. Every member of U reaches 2²⁷, so the [shift estimate](Bluestar53Shift.lean) can reserve at least eleven places in all three size bounds. This recovers the exponent 2034 from Bluebell53. The [extra witnesses](Bluestar53Spare.lean) therefore give

    |U| ≥ B + 5 + E
    |R| + |H| ≥ 2B + 5 + E.

If E ≥ 5, these inequalities give |U| ≥ 20 and |R| + |H| ≥ 30. Since |R| ≤ 18, at least twelve primes reach 2¹⁰⁷. Now Bluebell53 gives |U| ≤ 19, a contradiction. Hence [E ≤ 4](Bluestar53Count.lean).

## Two kinds of mixed divisors

The sum of the prime multiplicities of the five odd parts is at most E. At a base with multiplicity at least three, the Bellflower53 argument pairs the least prime with each other prime factor. Each pair contributes another qualifying index. This leaves at most two distinct primes at that base, and at most three factors counted with multiplicity if two distinct primes occur.

Every divisor greater than one is therefore a prime power, a product kℓ of distinct primes, or k²ℓ for distinct primes k and ℓ. Prime powers are covered by Azalea53. The two mixed cases use a common test. Write t = ν₂(νₛ(n)), take i = 1 or 2 and put X = (s^(2^t))^(k^(i−1)). For i = 1 choose k < ℓ. For i = 2 the squared prime k can be the larger one.

For the corresponding index factor F, the [product identity](Bluestar53Factor.lean) is

    F (X^k + 1)(X^ℓ + 1) = (X^(kℓ) + 1)(X + 1).

The factor F is odd. If F = q and p⁷ divides q + 1 for a support prime p, the sum of the right side and (X^k + 1)(X^ℓ + 1) vanishes modulo p⁷. The [height bound](Bluestar53Range.lean) gives k < 512 and a row-specific upper bound for ℓ. For p = s the sum is 2 modulo p. For every other p, the [residue test](Bluestar53Rows.lean) lifts the possible exponents through five successive powers of p. The [period argument](Bluestar53Exclude.lean) shows that a hit modulo p⁷ would survive all five levels.

Thus every nontrivial divisor supplies a qualifying index. Counting these alongside the five dyadic indices gives B ≤ 5 + E ≤ 9, contradicting B ≥ 10.

## The equality case

Once B ≤ 9, at most four indices can lie outside the five dyadic ones. The same argument now shows that every index qualifies and E = B − 5. In particular, [bst_nine](Bluestar53Nine.lean) shows that B = 9 forces E = 4, |U| ≥ 18 and |R| + |H| ≥ 27. The intermediate shift and extra-witness bounds need only B ≥ 9, since this already forces |U| ≥ 11.

## Reproduction

The [independent checker](check.py) compares a sweep over consecutive exponents modulo p⁷ with fixed-width exponentiation on lifted representatives. It records 4,263,020 direct tests for p different from s, and 80,264 representative tests across 1,252 rows. The [log](independent.log) gives the counts by base and multiplicity.

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Bluebell53Complete and its dependencies already built.

Check the [audit](audit.py) for 123 named reports against the standard axioms propext, Classical.choice and Quot.sound. Check the [kernel replay](kernel.log) for 357 declarations including 347 theorem declarations, zero omissions and agreement with a clean archive build.
