# Fern | A height bound without exceptional exponents

## What is proved

[fern_forest](FernForest.lean) proves **4h ≤ e + 1** for every odd exponent e and every nonempty [NettleForest](../nettle/NettleForest.lean) with root product dividing 2ᵉ + 1. Here h is the cost of the least label. The labels may be composite. There is no size threshold or exceptional set.

[fern_candidate](FernForest.lean) transfers this result to the restricted five-prime support case of Erdős 1052. Assume `FiveNoFive.Data n S` and `CamelliaFree n S d` as in [Camellia](../camellia/README.md). In particular, e = v₂(n), d > 1 divides 2ᵉ + 1, 3 ∤ d and the associated forest has zero odd cost. Let j = ⌊log₂ d⌋ + 1, D = 2ʲ − d and h = bayHeight d, the least odd integer at least j − ⌊log₂ D⌋. Put X = 2^(j−h). [fern_data](FernEdge.lean) adds two necessary conditions when 2j ≤ e.

| Case | Necessary condition |
|---|---|
| e = 4h − 1 | 4D ≥ 7X |
| e = 4h + 1 | 4D ≥ 5X |

For s = ⌊log₂ e⌋ ≤ 14 the pointwise bound implies 4h + s ≤ e + 15. For larger s the logarithmic target remains stronger. [Edelweiss](../edelweiss/README.md) supplies that target outside its exceptional sets on the stated bands. The full logarithmic bound, the original cost problem and Erdős 1052 remain unresolved.

## A divisor inequality

Suppose d > 1 divides 2ᵉ + 1, e is odd and `Ivy (d−1)` holds. This binary rule starts from zero and permits appending a zero or a group of four ones. For nonnegative integers a, u and q with

    e = 2a + u,    B = 2ᵘ,    B · |2ᵃ − d|² + 1 = d q,

[fern_quotient and fern_positive](FernDecode.lean) give

    49 · 2^((u+1)/2) < 32q,    2401B < 512q²,    q² > 4B.

This uses neither the forest nor a primality assumption on d. In particular the characteristic polynomial Bz² − qz + 1 has positive discriminant. The result is specific to the digit condition and odd e.

For arbitrary exponents, [fern_discriminant](FernCount.lean) handles the more restrictive EdelPath condition, q > 1 and u > 0. Given M ≥ 128, the inequality q² > 4B holds for 100M < e ≤ 200M outside a single set E with |E|⁵ ≤ 2²²⁵ M³. This counts integer exponents, with no density assertion inside the eligible candidates.

## Proof map

1. In the case q² ≤ 4B the [Rose](../rose/README.md) recurrence grows slowly. Its signed norm has the form (U+V−P)² ≤ 4UV. If V ≤ k²P then (U−V−P)² ≤ 4VP gives U ≤ (k+1)²P. Iterating and using the terminal norm gives [an integer H](FernTerminal.lean) satisfying

       2 ≤ H ≤ 2(⌊a/u⌋+3)²,    B ≤ qH²,    4B(H−1)² ≤ q²H².

   This argument requires q > 1 and u > 0. In particular q ≤ 16(⌊a/u⌋+3)⁴ and ⌊√(4B)⌋ − q ≤ 16(⌊a/u⌋+3)². For the arbitrary-exponent count, [FernLift](FernLift.lean) reconstructs q from the low 2⌊log₂ M⌋+20 bits and u. [FernGrowth](FernGrowth.lean) absorbs the count of u values into the power estimate using (16/13)²⁵⁰⁰ ≤ 2⁷⁴⁹.
2. The root of a single path is 1 modulo 8. Each prime factor is 1 or 3 modulo 8 since −2 is a square, and the path step excludes residue 3 for the root. On the lower side e = 2j+u the case q² ≤ 2B would force H ≤ 3, then B ≤ 9q and q ≤ 18. [FernFloor](FernFloor.lean) rules out the remaining powers and treats q = 1 separately. The sharp deficit D < 2X then gives the height bound. [FernUpper](FernUpper.lean) treats the opposite side using B < 2q and the same deficit.
3. Multiple leaves give j ≥ 2h+2 and an upper bound on the quotient from the total deficit. Combining the reverse bound of Nettle with Ulex leaves just (h,e,j) = (5,17,12) and (7,25,17) on a potential violation. [FernCases](FernCases.lean) rules out the corresponding cofactor intervals by divisibility.
4. For the stronger divisor inequality, the allowable eight-bit windows in [FernDigits](FernDigits.lean) force 32D < 49X if 4D < 7X, and 32D < 34X if 4D < 5X. Rounding D by one and bounding q would then force 4q² ≤ 11B at the respective edges. The terminal estimates give H ≤ 5 and q ≤ 68. [FernFinite](FernFinite.lean) and [FernExclude](FernExclude.lean) exclude the last cases by exact checks and residues. [FernSharp](FernSharp.lean) treats the other digit ranges directly. Finally, any counterexample with Ivy digits would have d ≥ 121, q ≤ 2B and 4|d−2ᵃ| < d. Ivy excludes d ≥ 2ᵃ at that distance. The lower-side construction with h = a − ⌊log₂(2ᵃ−d)⌋ completes the proof.

## Replay

Use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/fern/verify-all.sh` from the extracted complete archive. The script checks the manifests and compares each rebuilt axiom report byte for byte. For the original upstream objects, add them to `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`. See the [portable source notes](../camellia/README.md) for scope.
