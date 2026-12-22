# Next target for the remaining equality case

**Proof plan only.** The statements proposed here have not been verified in Lean. The checked results and exact assumptions are in [README.md](README.md).

For the restricted candidate of [hibiscus_candidate](HibiscusCandidate.lean), assume 4h + ⌊log₂ e⌋ > e + 15 and e = 4h − 1. Put u = e − 2j > 0, A = 2ʲ, B = 2ᵘ, D = A − d and X = 2^(j−h). Write dq = BD² + 1. The proved width inequality gives u² < 6e − 3u. The next proposed target is

    u² ≤ 4e + 13u.

## A bound on the first few costs

By [GardeniaEquality](../gardenia/GardeniaEquality.lean) we have h ≡ 5 modulo 12. The only leaf is m = 2ʰ−1, and the first two costs above it equal 1 by [GardeniaLabels](../gardenia/GardeniaLabels.lean) and its parent lemma. The first two parent labels are 2·2ʰ−3 and 4·2ʰ−7. To extend the argument, prove that each actual cost is 1 modulo 4. Use the upward induction in [yarrow_prefix](../yarrow/YarrowPrefix.lean) to propagate the root residue modulo 5 to children via `wattle_back`, `violet_phase` and `yarrow_parent`. The root residue is available from `camellia_mod` and `wattle_path`. The abstract WattlePath alone may shorten a step.

If four consecutive costs above m were all 1, the fourth parent would be 16·2ʰ−31, divisible by 13. Costs 1,1,1,5,1 would give the fifth parent 512·2ʰ−963, divisible by 7. Both values exceed their indicated divisors. Thus the worst available prefix should have costs 1,1,1,5,5, and the remaining tail is bounded geometrically. In the normalized deficit, each parent contributes 2 raised to the negative cumulative cost. Handle paths ending before these steps separately. This should give

    D/X ≤ 1 + 1/2 + 1/4 + 1/8 + 1/256 + 1/4096 = 7697/4096.

Since h ≥ 12 and j−h ≥ 6 by the proved failure bounds, deduce 2000d ≥ 1999A and 1000(D²+1) ≤ 3532X². Then 1999qA ≤ 7064BX². Square, use 2(BX²)² = BA² and 2·7064² ≤ 25·1999² to get **4q² ≤ 25B**. This is the next intermediate theorem to try.

## Refining the recurrence

For Rose states initially (x,y) = (D,−1), set P = 5Bx−qy and take steps Bz = qx−y followed by (x,y) ↦ (z,x). Try preserving

    x > 0,   y ≥ −1,   3y ≤ qx,   2qy ≤ 3Bx.

The lower bound 9B ≤ 2q² follows from [fern_positive](../fern/FernDecode.lean). The stronger upper bound above gives the desired sign in

    P′ = 4qx−5y,
    4P² − B(P′)² = (25B−4q²)(4Bx²−y²).

Use the invariant and q² ≤ 25B/4 to show 4Bx² ≥ y², checking the initial negative y separately. Initially P₀² = (5BD+q)² ≤ 25BqA by dq = BD²+1. Write j = nu+w with w < u. The bound 104u < e implies n ≥ 1. Iterating and using 2P ≥ 7Bx should yield

    49B x² ≤ 100·4ⁿ q·2ʷ.

At the terminal step 2ʷz = qx−y we have y ≥ 0. This gives 49xz ≤ 625·4ⁿ. For H = 1+xz one obtains H ≤ 14·4ⁿ. Reuse the terminal argument in [FernTerminal](../fern/FernTerminal.lean) to get B ≤ qH². It follows that

    B ≤ 25H⁴/4 ≤ 240100·2^(8n) < 2^(8n+18).

Thus u ≤ 8n+17 and u² ≤ 8j+17u = 4e+13u. Even if proved, this would narrow the equality case and would leave the general logarithmic estimate open.
