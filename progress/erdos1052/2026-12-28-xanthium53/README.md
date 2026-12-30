# A search with a bound on the number of remaining vertices

The theorem [xnt_complete](Xanthium53Complete.lean) turns a successful finite test at k into more than k + 20 distinct binary primes, under the hypotheses of [Wormwood53](../2026-12-28-wormwood53/README.md). It also gives more than k residual ordinary vertices after removing the eighteen fixed ones. This package checks the example k = 6. Larger counts require separate decisions.

## Endpoints

Write R(W) = ∏ q/(q+1) over W, and P = a/b for the current normalized product. Put s = 2⁵⁵ and δ = (s+1)/s. The test requires P > δ at each prefix. Since 1/δ ≤ P R(W) ≤ δ, there must be a least remaining vertex m. If |W| ≤ k then

    1 − R(W) ≤ ∑ 1/(q−1) ≤ k/(m−1).

[The bound](Xanthium53Bound.lean) implies (P−δ)(m−1) ≤ kP. The lower bound is inherited from [Watercress53](../2026-12-28-watercress53/README.md). [Cross multiplication](Xanthium53Range.lean) gives the integer interval

    lo = ⌊(sb−1)/(a(s+1)−sb)⌋ + 1,
    hi = ⌊kas/(as−(s+1)b)⌋ + 1.

## Search

[The recursion](Xanthium53Search.lean) counts down the remaining cardinality cap. At zero the strict gap excludes an empty completion. At positive k we also raise the lower bound above the previous vertex. The enumeration from [Wallflower53](../2026-12-28-wallflower53/README.md) covers every possible m using the available odd factors, powers of two, residue conditions and the base-five Fermat test. A candidate q with 901 dividing q+1 must satisfy q ≡ 3 modulo 8 by Wormwood53. All surviving candidates lead to a recursive check after the product and pool updates, with cap k−1.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) verifies 10,000 random product bounds and compares the integer upper endpoint with exact rational arithmetic. It checks the six-vertex example by scanning consecutive integers and dividing each eligible shift by the available primes. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Wormwood53Complete` and its dependencies on `LEAN_PATH`.

The [kernel replay](kernel.log) checked 24 declarations including 17 theorem declarations. It excluded the compiler-generated recursion helper for `xntRun`. Every theorem was checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
