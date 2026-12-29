# Index 60 forces a prime power in the binary exponent

Assume `D : FiveNoFive.Data n S`, e = `padicValNat 2 n` ≥ 17, binary odd cost thirteen and `kdnM n S = 60`. The [conclusion](Vaccinium53Complete.lean) `vac_complete` proves that e = p^k for a prime p ≥ 31 with p ≡ 1 modulo 6 and an integer k ≥ 1.

Equivalently, `vac_raise` raises the lower bound on the dyadic index to 61 at this cost whenever e is not a prime power. The index and e are separate quantities. The conclusion still permits prime e and higher powers of a single prime. It does not exclude index 60 or resolve Erdős 1052.

## Why two distinct prime divisors cannot occur

Suppose two distinct primes divide e. Their restricted binary forests are disjoint by [Tussilago53](../2026-12-28-tussilago53/README.md). [Ulmus53](../2026-12-28-ulmus53/README.md) shows that exactly fourteen keys are selected and that the two forests have different residual labels, 17 and 53. [Urtica53](../2026-12-28-urtica53/README.md) places each forest's weight in a narrow interval about a power of two.

For each forest let X be its subset of the fourteen keys. The lemma `vac_seventeen` requires that X contain 31 or 37 for residual label 17. The lemma `vac_fiftythree` requires that X contain both for label 53. Either allocation thus puts a common vertex in disjoint forests.

The [table](Vaccinium53Data.lean) verifies positive denominators and exact rational factors for every key. The [soundness proof](Vaccinium53Sound.lean) uses multiplicativity of the odd support product and induction over the table to cover every subset. For an accumulated weight a/b the lower endpoint forces the candidate exponent k to satisfy

    k ≤ m = floor(log₂(floor(1000000 a / (999919 b)))).

The upper endpoint would then require 1000000 a ≤ 1000011 b · 2^m. Each rejection verifies the strict reverse inequality in natural numbers.

| Residual label | Fixed membership among 31 and 37 | Rejected subsets |
|---|---|---:|
| 17 | [Neither](Vaccinium53Bare.lean) | 4,096 |
| 53 | [Neither](Vaccinium53Bareb.lean) | 4,096 |
| 53 | [Only 31](Vaccinium53First.lean) | 4,096 |
| 53 | [Only 37](Vaccinium53Second.lean) | 4,096 |

The four scans cover just the cases needed for the contradiction. Both tests at label 53 reuse the result for neither key.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The seven modules include nineteen named theorem reports. The [independent checker](check.py) compares exact rational arithmetic against the integer test on all 32,768 subsets with their two possible labels. It finds three admissible subsets per label and checks all their intersections. The full lists in the [log](independent.log) are numerical cross-checks. The Lean proof needs only the four exclusions above.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Urtica53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Thymus53, Tilia53, Eyebright, Lilac53 and Lotus53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 35 declarations including 28 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
