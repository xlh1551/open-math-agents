# At most eleven divisor indices at index 60

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. At index 60 the repeated bases are 11, 17, 19, 53 and 79. Write uₛ for the odd part of νₛ(n), and B for the sum of their five divisor counts τ(uₛ).

The conclusion of [bfl_complete](Bellflower53Complete.lean) is **B ≤ 11 when the index is 60**. The companion statement `bfl_raise` gives index at least 61 if B ≥ 12. The case of index 60 and B ≤ 11 remains open.

## How a product of two primes supplies an extra index

Fix a base s and write νₛ(n) = 2ᵗu. For distinct primes k < ℓ with kℓ dividing u, set X = s^(2ᵗ). The [product identity](Bellflower53Factor.lean) for the cyclotomic value F at index 2^(t+1)kℓ is

    F (X^k + 1)(X^ℓ + 1) = (X^(kℓ) + 1)(X + 1).

The dyadic factor X + 1 accounts for the only factor of two in X^(kℓ) + 1. Thus F is odd. If F = q and p⁷ divides q + 1 for a support prime p, then p⁷ divides

    (X^(kℓ) + 1)(X + 1) + (X^k + 1)(X^ℓ + 1).

This implication requires no division modulo p. The [height estimate](Bellflower53Pair.lean) gives a finite range for ℓ under the numerical condition k²ℓ ≤ u. Only kℓ needs to divide u.

## The finite test

For p = s the sum is 2 modulo p. Otherwise X and X^k share the periods from Aster53. The [rows](Bellflower53Rows.lean) retain the exponents that give zero at each successive power of p. The [exclusion argument](Bellflower53Exclude.lean) shows that any hit modulo p⁷ would survive through p⁵. The [finite decisions](Bellflower53Table.lean) test 206 choices of s, t and k across the other support primes.

## Why eleven is the upper bound

Suppose B ≥ 12. By [Begonia53](../2026-12-28-begonia53/README.md), the total prime multiplicity M of the five odd parts is at most the number E of qualifying indices outside the dyadic ones, and B + E ≤ 16. Hence M ≤ E ≤ 4.

If u has multiplicity m ≥ 3, take k to be its least prime factor. For any other prime factor ℓ, the cofactor u/(kℓ) exceeds one, so it is at least k. This proves k²ℓ ≤ u. Each product kℓ supplies a distinct qualifying index [outside the m prime powers](Bellflower53Count.lean). Two such products would require at least five places. Even one forces m ≤ 3.

The [local estimate](Bellflower53Bound.lean) is 3τ(u) ≤ 3 + 5m. For m ≤ 2 use τ(u) ≤ 2^m. For a single prime use τ(u) = m + 1. For two primes with m = 3 use τ(u) ≤ 6. Summing gives 3B ≤ 15 + 5M ≤ 35, contradicting B ≥ 12.

The [independent checker](check.py) evaluates 619,840 residue cases directly, including p = s and exponents from zero to the height cap. It also checks the counting argument over all 131,072 positive odd integers below 2^18. See the [numerical log](independent.log).

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Begonia53Complete and its dependencies already built.

The [audit](audit.py) checks 38 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 86 declarations including 78 theorem declarations with zero omissions. A clean archive build reproduced all reports and the kernel replay.
