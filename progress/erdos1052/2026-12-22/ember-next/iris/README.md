# Iris | A narrower range for possible failures

## What was proved

[iris_candidate](IrisCandidate.lean) uses the [Camellia](../camellia/README.md) assumptions `FiveNoFive.Data n S` and `CamelliaFree n S d` for Erdős 1052. Set e = v₂(n), j = ⌊log₂ d⌋ + 1, D = 2ʲ − d, h = bayHeight d (the least odd integer at least j − ⌊log₂ D⌋), u = |e − 2j| and g = e + 4 − 4h. Every failure of 4h + ⌊log₂ e⌋ ≤ e + 15 satisfies all the following conditions.

- e ≥ 65,536 and **146u < e**. For e ≥ 524,288 the stronger **223u < e** holds.
- **2u² < (3e + u)g** and g ≤ ⌊log₂ e⌋ − 12.
- If e < 524,288 then e = 4h − 1.
- Whenever e = 4h − 1, necessarily 2j < e, h ≡ 41 or 53 modulo 60, e ≡ 163 or 211 modulo 240 and **u² + 6(j mod u) ≤ 3e + 9u**. This implies the earlier target u² ≤ 4e + 13u. In this case [iris_equality](IrisEdge.lean) also constructs q with dq = 2ᵘD² + 1 and 4q² ≤ 25·2ᵘ.

The thresholds 65,536 and 524,288 and the two residue restrictions come from [Hibiscus](../hibiscus/README.md). The restrictions on u improve [Gardenia](../gardenia/README.md) throughout the failure range. The logarithmic estimate for all candidates, the original cost estimate, the Birch alternative and Erdős 1052 remain open.

[iris_bound](IrisDivisor.lean) proves the inequality 2u² < (3e + u)g whenever 2j ≤ e, even if the logarithmic estimate holds. [iris_narrow](IrisForest.lean) applies to a nonempty prime-labelled forest under the lower-side hypotheses. The new coefficient improves the earlier one when 3u < e. Both estimates remain available.

## A divisor result

Let d > 1 divide 2^(a+c) + 1 for a < c with a+c odd. Assume the binary digits of d−1 can be formed by appending zeros or blocks of four ones to zero. For any H ≥ 0, [iris_divisor](IrisDivisor.lean) proves

    2^H |d − 2^a| ≤ 2^a    implies    4H(a+2c) < c(5a+c).

Neither a forest nor primality is needed. This improves the Gardenia estimate for c < 2a. The vertical bars denote absolute value.

## Why the estimates improve

1. In the equality case, a single leaf forces an actual chain of parents. [IrisParent](IrisParent.lean) propagates residues modulo 5 from the root and shows each internal cost is 1 modulo 4. If 4096D > 7697·2^(j−h), the first three parents have cost 1. For the fourth parent a cost of 1 would give a prime divisible by 13 and larger than 13. After a cost of 5, the next cost cannot be 1 by the same argument with 7. Larger costs contradict the remaining deficit. [IrisPrefix](IrisPrefix.lean) and [IrisCap](IrisCap.lean) turn the resulting bound on D into 4q² ≤ 25B with B = 2ᵘ.
2. In the recurrence Bz = qx−y starting at (D,−1), use the quantity P = 5Bx−qy. On passing to (z,x), the identity 4P²−B(P′)² = (25B−4q²)(4Bx²−y²) gives BP′² ≤ 4P². The proof uses 9B ≤ 2q² from Fern and preserves 2qy ≤ 3Bx. After n = ⌊j/u⌋ steps the remaining exponent is w = j mod u. With 2ʷz = qx−y, [IrisEnd](IrisEnd.lean) gives 49xz ≤ 475·4ⁿ and 1+xz ≤ 10·4ⁿ. Here n denotes a step count, separate from the candidate integer.
3. Put m = min(w,u−w). Choose (a,b) = (x,z) when m = w and (z,x) otherwise. [IrisTerminal](IrisTerminal.lean) gives 1+ab = 2ᵐt and qt = 2^(u−2m)a²+b². If m ≥ 3 and u ≥ 3m+3, expansion gives qta² + 2·2ᵐt ≡ 1 modulo 2^(m+3). Modulo 4 this gives q ≡ t. Since qd ≡ 1 modulo B, cancellation gives d ≡ ta² + 2·2ᵐ modulo 2^(m+3). If 0 < ta² ≤ 2ᵐ then the three bits of d−1 beginning at position m would be 010. [IrisWord](IrisWord.lean) checks this exclusion using five-bit windows in Lean. Thus **ta² > 2ᵐ** by [IrisObstruction](IrisObstruction.lean).
4. In the equality case, take H = 10·4ⁿ. Multiplying Ba² ≤ qH·2ᵐ by t gives B·2ᵐ < qH² in the preceding range. Since B ≤ qH·2ᵐ, this yields B² ≤ q²H³. The same follows directly if m ≤ 2. In the central range u ≤ 3m+2 use 2ᵐ ≤ H. [IrisCount](IrisCount.lean) gets u ≤ 6n+12, which gives the stated remainder bound.
5. In the general case, [IrisExponents](IrisExponents.lean) uses ta² > 2ᵐ with the separate bounds a < 2ᴬ and b < 2ᶜ. This gives 2m < 3A+C. [IrisRegions](IrisRegions.lean) treats the two orientations and the central range. [IrisGrowth](IrisGrowth.lean) inserts the Gardenia bounds to obtain 2u² < (3e+u)g. Upper-side failures already have u ≤ g+2. [IrisTight](IrisTight.lean) obtains the factors 146 and 223 using the equality estimate and the general estimate respectively.

## Verification

The 23 new Lean modules have 45 theorem reports. To rebuild the complete archive use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies built on `LEAN_PATH`. Set `TMPDIR` to a scratch directory. Run `bash ember-next/iris/verify-all.sh` in the extracted archive. To use the original upstream objects, add them to `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`. See [Camellia](../camellia/README.md) for the scope of the portable declarations.
