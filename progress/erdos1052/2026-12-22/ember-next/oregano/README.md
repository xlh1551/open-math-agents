# Oregano | A simultaneous bound for the width and height gaps

Under [the restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`, let e = v₂(n), h = bayHeight d and j = bayWidth d. Write u = |e−2j|, G = e+4−4h and L(p) = 9p⌊(p+5)/4⌋.

[OreganoData](OreganoData.lean) proves that **every divisor p ≥ 23 of e** satisfies

    e ≤ L(p) max(8⌊log₂ p⌋+16, u+G+15).

This holds without assuming failure of the height estimate. For any failure of 4h+⌊log₂ e⌋ ≤ e+15, the second argument of the maximum can be replaced by u+⌊log₂ e⌋+3. The bound improves the dependence on large u in [Tansy](../tansy/README.md). It leaves the prime case and the general height and cost goals open.

## Numerical lemma

[OreganoNumeric](OreganoNumeric.lean) proves T ≤ H^(9k) under the following assumptions. The variables except x are natural numbers.

    2 ≤ N,  2n ≤ N,  1 ≤ B ≤ W²,  1 ≤ q ≤ W,  R² = BT
    x² + 4B = 4qRTⁿ + q²,    T+1 divides x + q + 2RTⁿ
    64W² ≤ H,  (16N⁴)² ≤ H,  b ≤ 1,  4k = 2n+4+2b,  k ≥ 7.

The argument adapts [Sedge](../sedge/README.md). Put U = T+1. A bound h₀ in `SedgeBox` for an integer α provides representatives z of αRᵇUⁱ modulo Uᵏ satisfying

    Nⁱ |z| ≤ h₀ N^(k−1) R U^(k−1)

for all i ≥ 0 and both b = 0,1. [OreganoBox](OreganoBox.lean) uses **two bounds together**, one for α at 2Wf and one for Rα at 2W²f. Multiplication by R costs a factor of 2W in f. The first new bound follows from the previous second one. For the other use R² = BT, the cost of 2 for multiplication by T, and B ≤ W². See [OreganoRadius](OreganoRadius.lean).

Put Z = (2(−1)ⁿR−q)x, C = q²+4B, D = Z−C and A = Z²−C². U divides D and A. [OreganoCost](OreganoCost.lean) shows multiplication by A costs at most 550W⁴. With I = 32W² and H₀ = 2I this is at most I². [OreganoRecurrence](OreganoRecurrence.lean) bounds (2C)ʳAʲDⁱ at **H₀ʳ I^(i+2j)** whenever 2k ≤ r+i+2j. At i+1 use

    (2C)^(r+1) Aʲ D^(i+1) = (2C)ʳ A^(j+1) Dⁱ − (2C)ʳ Aʲ D^(i+2).

Both terms have the same bound H₀ʳ I^(i+2+2j). Their sum is the required bound. The base cases use divisibility by Uᵏ or repeated multiplication by A. At r = 2k−1 add back the constant using I+C ≤ H₀.

[OreganoApply](OreganoApply.lean) produces a representative z for (2C)^(2k−1) Z Rᵇ of absolute value at most 2W H^(2k) N^(k−1) R U^(k−1). For the fourth power [OreganoSmall](OreganoSmall.lean) uses (2W)⁴ ≤ H², R⁴ ≤ H²T² and (16N⁴)^(k−1) ≤ H^(k−4), since k−1 ≤ 2(k−4). This gives |z|⁴ ≤ H^(9k) T^(4k−2). When T > H^(9k), the original expression has absolute value strictly above |z|, while the sum of the absolute values is below Uᵏ. Congruence rules this out.

## Application and verification

For p = 2n+1 dividing e = pv, set N = p, k = ⌊(p+5)/4⌋, T = 2ᵛ, B = 2ᵘ, R = 2^((v+u)/2), H = 64W² and

    W = 2^w,   w = max(4⌊log₂ p⌋+5, ⌈(u+G+8)/2⌉).

Under a putative violation of the bound the forest has a single path and d > 2ᵛ+1. [OreganoDivisor](OreganoDivisor.lean) reuses the square equation, shift and divisibility from Poppy, Reed and Sedge. [OreganoTransfer](OreganoTransfer.lean) then converts the numerical result to the claimed inequality.

Run `python3 -B check.py` here for 3,277 coefficient checks, 40,000 instances of the recurrence costs, and 276,920 scale and rounding checks. These finite checks complement the universal Lean proofs.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Narcissus on LEAN_PATH. The two clean replays use prebuilt portable and original dependencies respectively. Run `bash verify-all.sh` for the cumulative portable build with matching Mathlib. See [Kerria](../kerria/README.md) for the partial cache overlay. The supplement contains only Oregano.
