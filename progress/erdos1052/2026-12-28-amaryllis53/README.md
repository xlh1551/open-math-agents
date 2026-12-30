# Ordinary outside roots exceed 134,217,728 at index 60

Under FiveNoFive.Data n S, assume ν₂(n) ≥ 17 and oddCost S (sourceForest n S 2) = 13. The repeated bases are 11, 17, 19, 53 and 79. An ordinary outside prime is a root if it divides s^νₛ(n) + 1 for some s in S.

[aml_complete](Amaryllis53Complete.lean) proves that if kdnM n S = 60 then every such root exceeds 2^27. The corollary **aml_raise** proves that any such root at most 2^27 forces kdnM n S ≥ 61. This improves the previous lower bound of 2^24. It leaves the case of larger roots open.

## A single large prime factor

Consider an ordinary outside prime p with p ≥ 58,000 and p+1 ≤ 2^27. The shift p+1 has room for at most one factor r ≥ 58,000 that is prime, counted with multiplicity. Indeed 58,000² exceeds the cap. The [factorization](Amaryllis53Factor.lean) writes p+1 = 2^i w r with i ≥ 1. Every prime factor of w belongs to the earlier catalogue of allowed prime bases. Either r = 1 or r is itself a smaller ordinary outside prime.

The [scan](Amaryllis53Scan.lean) starts with r = 1 and enumerates the other factors of the shift. For each surviving candidate p with 2p at most the cap, a recursive call uses r = p. The sieve, congruence and Fermat tests retain every genuine prime in range. [Strong induction](Amaryllis53Reach.lean) first locates a smaller r and then the original p. Exhausting the recursion budget returns failure, so a successful finite check cannot silently lose a required continuation.

## The three candidates

Ordinary outside roots have residue 1 modulo 3072. The [finite check](Amaryllis53Test.lean) limits this class to 623,617, 10,383,361 and 68,662,273. Yellowwood53 excludes the first two. The last fails the stronger congruence modulo 24,576, so a genuine root of that size would have to divide 17^a + 1, where 512 divides a. The [power certificate](Amaryllis53Power.lean) checks that 17^(512 × 67,053) is 1 modulo 68,662,273. Since 67,053 is odd, raising 17^a to this exponent would give both 1 and −1, which is impossible.

The [independent calculation](check.py) checks the recursive scan against a separate enumeration that repeatedly adds admissible primes until the set stops growing. Both methods give the same 1,887 survivors. The [recorded results](independent.log) include the exceptional chain and modular witness.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Amaranth53Complete` and its dependencies on `LEAN_PATH`. Keep the sibling releases available for the arithmetic checker.

The [kernel replay](kernel.log) checked 54 declarations including 43 theorem declarations. The only omission was the compiler-generated partial implementation of `amlWalk`. The logical definition and every theorem were checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
