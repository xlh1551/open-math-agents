# A bounded search for residual forests

Given a listed row r from [Viscaria53](../2026-12-28-viscaria53/README.md), [wcr_complete](Watercress53Complete.lean) proves that a successful Boolean test precludes any ordinary forest completing r. The proof applies independently of the size of a proposed forest. This package checks the test on the eleventh row and leaves the combined seventeen-row exclusion open.

## Exact endpoints

Use s = 2⁵⁵ and δ = (s+1)/s. Let P = a/b be the current normalized product, with b > 0. Before searching a prefix we check P > δ. This rules out an empty remaining forest, since every completion W must have P R(W) ≤ δ, where R(W) = ∏ q/(q+1) on W.

For nonempty W, let m be its least vertex. [Vinca53](../2026-12-28-vinca53/README.md) gives (m+1)/δ ≤ Pm and (P−δ)(m−1) ≤ 2(|A|+2)P, where A is the set of available factors. The current pool length k bounds |A|. The [lower](Watercress53Lower.lean) and [upper](Watercress53Upper.lean) calculations give integer endpoints

    lo = ⌊(sb−1)/(a(s+1)−sb)⌋ + 1,
    hi = ⌊2(k+2)as/(as−(s+1)b)⌋ + 1.

[The interval lemma](Watercress53Range.lean) also raises the lower endpoint to one above the last removed vertex when needed.

## Recursion

If the interval is empty, the branch closes. Otherwise [Wallflower53](../2026-12-28-wallflower53/README.md) enumerates the possible values q for m. Each continuation updates the numerator to aq, the denominator to b(q+1), and the available factors by inserting q after spending the odd factors of q+1. The [induction](Watercress53Search.lean) uses coverage of the actual least vertex to pass a putative completion to the next depth with that vertex removed. Exhausting the depth allowance always gives failure. A successful run therefore contradicts any putative completion.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Five modules report nine theorems. The [independent checker](check.py) verifies 20,000 endpoint computations and uses exact trial division to check the eleventh row. It visits eight prefixes and 51 candidates. The full depth allowance of 28 succeeds and an allowance of four fails. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Wallflower53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Viscaria53 package.

The [kernel replay](kernel.log) checked 29 declarations including 20 theorem declarations. It excluded one compiler-generated recursion helper for `wcrRun`. Every theorem was checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
