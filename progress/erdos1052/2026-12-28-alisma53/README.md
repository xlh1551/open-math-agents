# A sound ordered search using packed residue tables

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. An ordinary outside prime is a root if it divides some s^νₛ(n) + 1 with s in S. The five repeated primes in S are 11, 17, 19, 53 and 79. The [current bound](../2026-12-28-ajuga53/README.md) is 19 roots.

The theorem [ali_bound](Alisma53Complete.lean) gives a way to prove any proposed upper bound k. It requires two certified tables and successful rejection on a collection of search pieces covering all prefix numerators, remaining sizes and sequences of candidate primes. Pieces may overlap. For k = 18 we plan to reserve 19 roots and check six steps. **The table certificates and finite search decisions are still needed for this application.**

## Why the scan can stop early

The [preceding reduction](../2026-12-28-alder53/README.md) splits the odd part of the candidate shift as w = v z. A table groups possible z by residue modulo 1536. Its row is a natural number with digits in base 2^45, smallest entry first. A row can hold up to 56 useful digits. The [coverage check](Alisma53Scan.lean) tests all generated products using four residue intervals of length 384. To find z, the membership check can pass only digits strictly below z. So if the true shift 2^i v z is within the upper bound, the scan cannot stop at an earlier digit for exceeding that bound.

[Alisma53Lookup](Alisma53Lookup.lean) uses the two possible congruences from Alder53. It verifies each inverse by multiplication and may skip a duplicate lookup when the first scan already covered the same residue. The [availability check](Alisma53Free.lean) takes a gcd with the product of the unavailable ordinary factors. [Alisma53Visit](Alisma53Visit.lean) uses a table only when at most one remaining prime may be a nonroot. With more possible nonroots it falls back to the full generator.

## From a candidate to a contradiction

[Alisma53Child](Alisma53Child.lean) proves that a genuine prime above 16,657 passes both the gcd sieve and the base-two Fermat test. The [common prefix lemma](Alisma53Prefix.lean) constructs one starting state shared by every successful computation under the contrary root count. The proof then follows the least remaining primes. It chooses the sequence before choosing any search piece. This order lets separate decisions restrict the starting state and any step along the path. A genuine state cannot be rejected by a piece that allows its sequence.

## Independent calculation

The [Python check](check.py) reconstructs the tables with 17,414 and 13,728 entries, tests their packed membership, and compares the surviving candidates with direct enumeration at all 4,226 table calls. It checks both gcd tests against individual divisibility tests. The [recorded run](independent.log) closes all branches within six steps, with 107,275 products reaching the shift tests out of 5,707,070 in the direct calculation. These finite counts are exploratory.

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Alder53Complete` and its dependencies on `LEAN_PATH`. The arithmetic check uses the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 releases.

The [kernel replay](kernel.log) checked 72 declarations including 48 theorem declarations. The only omissions were compiler-generated partial implementations of `aliFind`, `aliScan` and `aliNode`. The logical definitions and every theorem were checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
