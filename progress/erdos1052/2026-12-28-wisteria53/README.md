# At index sixty the binary exponent must be prime

Let e = padicValNat 2 n. Assume FiveNoFive.Data n S, e ≥ 17 and oddCost S (sourceForest n S 2) = 13. The theorem [wst_complete](Wisteria53Complete.lean) gives

    kdnM n S = 60  ⇒  e is prime, e ≥ 163 and e ≡ 1 modulo 6.

Under the same three hypotheses, wst_raise gives kdnM n S ≥ 61 whenever e fails any of those requirements. This excludes the prime squares remaining after [Viola53](../2026-12-28-viola53/README.md). The prime case remains open. This result neither exhibits an integer attaining index sixty nor excludes that index in general.

## How the seventeen exclusions fit together

A square would have a proper divisor at least 163. [Viscaria53](../2026-12-28-viscaria53/README.md) turns any such divisor into one of seventeen rows admitting a residual forest. Each row fixes a starting pool of factors and a normalized product P. With δ = 1 + 2⁻⁵⁵, a completion W must have 1/δ ≤ P R(W) ≤ δ, where R(W) is the product of q/(q+1) on W.

[Watercress53](../2026-12-28-watercress53/README.md) proves that a successful bounded run rules out that row. Each prefix requires P > δ, excluding the empty completion. Two integer inequalities bound the least remaining vertex. Every possibility occurs in the shift enumeration unless eliminated by a proved necessary condition. A continuation consumes the used odd factors, inserts the removed vertex into the pool and updates P. A run that exhausts its allowance of 28 levels or 48 doublings fails.

Sixteen modules evaluate the corresponding tests with `decide +kernel`. The eleventh result is already available from Watercress53. The [final module](Wisteria53Complete.lean) covers the actual list of rows, applies wcr_complete to each, and closes the hypothesis of vsa_prime.

## Independent arithmetic

The [checker](check.py) reads the rows from the pinned Viscaria53 table. It enumerates subset products by masks, tests the updated rational product directly and uses trial division on candidates. Across 6,220 prefixes the computation visits 37,528 candidates before the base-five test. There are 1,485 distinct candidate integers, including 236 primes and 1,249 composites. The base-five test agrees with trial division on these inputs. The Lean proof requires only that no eligible prime be rejected. The maximum visited depth is 26 and the largest upper endpoint is 8,049,853,920,750. See the [per-row results](independent.log).

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Seventeen modules report twenty theorems. Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Watercress53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Viscaria53 and Watercress53 packages.

The [kernel replay](kernel.log) checked 40 declarations including 40 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
