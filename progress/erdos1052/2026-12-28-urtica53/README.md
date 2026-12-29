# Restricted binary forests give a narrow interval about a power of two

Write e = `padicValNat 2 n`. Assume `D : FiveNoFive.Data n S`, e ≥ 17, binary odd cost thirteen and `kdnM n S = 60`. Let t ≥ 31 divide e. Write H for the anchor forest, K for the forest of (2^t + 1)/3 and V for H ∖ K. Suppose the selection is the fourteen mandatory keys A and the residual charges in K and V are one unit each at z and y, with {z, y} = {17, 53}. [Ulmus53](../2026-12-28-ulmus53/README.md) supplies these assumptions for each of two distinct prime divisors of e.

For X = K ∩ A the [conclusion](Urtica53Complete.lean) `urt_complete` gives j = charge K 2 < t. It proves that the following weight w lies in the stated interval for some natural number k.

    P(X) = ∏[q in X] llbY(q)
    w = 3 z · aubOdd S X · P(X) / llpRate(z)
    (999919/1000000) · 2^k ≤ w ≤ (1000011/1000000) · 2^k

The proof uses k = t − j. In particular the test depends only on z and X. It still requires a finite comparison to exclude disjoint qualifying selections.

## The two bounds

Write r and v for the ratios of K and V, R and T for the rates of z and y, and J for the Lotus tail factor. The [single-label calculations](Urtica53Price.lean) show that the restricted odd product is z times that of X. The two prices become

    J · P(X) ≤ R · r
    J · P(A ∖ X) ≤ T · v.

The full ratio v · r is at most B = `fmtRatio tmxH50.1` · (1 + 2⁻³⁰) by the Eutrema bound. Comparing the second inequality with the full price product gives

    999919/1000000 ≤ J · P(A) / (R · T · B) ≤ P(X) / (R · r).

For m = 3 · aubOdd S K, the restricted balance gives m · r · 2^j = 2^t + 1. The full ratio exceeds 2/3, so r also exceeds 2/3 and m · r exceeds two. This forces j < t. The [interval calculation](Urtica53Interval.lean) uses (1 + 2⁻³¹) / J ≤ 1000011/1000000 for the upper endpoint.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The three modules include eleven named theorem reports. The [independent calculation](check.py) checks the endpoint slacks with exact fractions and tests the product identities for all 32,768 oriented partitions of the keys. It uses the equality values in the complementary price and full ratio bounds for the test. These are numerical checks of the inequalities, without any claim that a corresponding number satisfying `Data` exists. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Ulmus53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Thymus53, Tilia53, Eyebright, Lilac53 and Lotus53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 19 declarations including 16 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
