# Hyssop | Prime exponents below a power of two

Assume `FiveNoFive.Data n S`, `CamelliaFree n S d`, and prime e = v₂(n). Set s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d and g = e+4−4h. A failure of 4h+s ≤ e+15 forces 2j < e. Put u = e−2j.

## Result

Suppose e+c = 2ᵃ with 1 ≤ c ≤ 15, a ≥ 8 and c ≤ 2ᴸ. Under a failure, [hyssop_prime](HyssopPrime.lean) proves

    u ≥ 2a−1   or   u+g+2L ≥ 2a+42.

For a ≥ 56 this yields u ≥ s+56+(a mod 2)−2L. Here s = a−1. The following table uses the least L separately for each c. The restriction e ≡ 1 modulo 6 fixes the parity of a and leaves only the displayed values of c.

| c | 1 | 3 | 7 | 9 | 13 | 15 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum u−s | 57 | 52 | 51 | 48 | 49 | 48 |

[hyssop_shift](HyssopPrime.lean) states the uniform +48 bound and the +57 Mersenne case explicitly. These are necessary conditions. The general inequality, cost estimate and Erdős 1052 remain open.

## Proof

Work with the [Ginger record](../ginger/GingerData.lean). Assume both alternatives fail. Put r = u−a and V = 2^⌊(u+3)/2⌋. Then 2 ≤ r ≤ a−3 by the oddness of u, and 2m = u+g gives m+L ≤ a+20. We have g+13 ≤ a, V ≤ 2ᵃ, and 2ʳ divides V.

[HyssopRange](HyssopRange.lean) proves k ≤ 2ʳ using the strict Xenon bound unless e+1 = 4h. In that case h is odd so e ≡ 3 and k ≡ 6 modulo 8. An overshoot would be at least 6 for r ≥ 3, impossible by the signed equation. At r = 2 an overshoot of at least 2 suffices. Put Δ = 2ʳ−k. Since Δ ≡ 2 modulo 4, it is at least 2. [HyssopEquation](HyssopEquation.lean) gives

    q ± V = 2ᵃΔ + ck + 3,
    q + Z ≡ 3 modulo 2ʳ,   where Z = cΔ.

Hence 2ᵃ < q < 2ᵐ, r ≥ 15, Δ ≤ 2^(m−a), and Z ≡ 2 modulo 4. In particular Z < 2²⁰. For smaller r use 2m ≤ 2a+r−13 to get narrower bounds on Z.

| r | w with Z < 2ʷ | test width W | Ivy prefixes |
|---|---:|---:|---:|
| 15–24 | 9 | 15 | 10 |
| 25 | 10 | 25 | 14 |
| 26–36 | 15 | 26 | 69 |
| ≥37 | 20 | 37 | 345 |

The four [kernel checks](HyssopCheck.lean) use a prefix of the divisor d to reconstruct q modulo 2ʷ, then Z, then d modulo 2ᵂ via d(3−Z) ≡ 1. [HyssopWord](HyssopWord.lean), [HyssopInverse](HyssopInverse.lean) and [HyssopTrial](HyssopTrial.lean) justify coverage, inversion and rejection of illegal Ivy digits. [HyssopSize](HyssopSize.lean) applies the rows, leaving Z = 2. In particular c = 1 and Δ = 2.

[HyssopResidue](HyssopResidue.lean) uses e ≡ 1 modulo 6, the cycle of 2 modulo 15, and the Xenon value of k modulo 120. Only a ≡ 3 modulo 4, u ≡ 7 modulo 8, e ≡ 7 modulo 120 survives. This forces m ≡ 3 modulo 4. But q+V = 2·2ᵃ+k+3 gives q < 2^(a+1), so 2^(m−2) < q < 2ᵐ forces m = a+1 or a+2. [HyssopBelow](HyssopBelow.lean) concludes the contradiction.

## Checks

Run `python3 -B check.py` here in the complete archive to enumerate candidates independently, including all Z ≡ 2 modulo 4 below each cutoff. For Lean 4.33.1 with Ginger and its dependencies on LEAN_PATH run `bash replay.sh /absolute/empty/directory`. Run `bash verify-all.sh` with matching Mathlib for a full portable rebuild. The two recorded replays start in separate empty output directories and use prebuilt portable and original dependencies respectively. The supplement contains Hyssop only.
