# Indigo | Prime exponents above a power of two

Assume `FiveNoFive.Data n S`, `CamelliaFree n S d` and prime e = v₂(n). Write s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d and g = e+4−4h. If 4h+s > e+15 then 2j < e. Let u = e−2j.

## Main statements

[IndigoPrime](IndigoPrime.lean) proves two restrictions on any such failure.

* If e = 2ᵃ+c with a ≥ 8, 1 ≤ c ≤ 15, c ≤ 2ᴸ, then u ≥ 2a−3 or u+g+2L ≥ 2a+42. For a ≥ 57 this gives u ≥ s+54+((a+1) mod 2)−2L.
* Combining with [Hyssop](../hyssop/README.md), if |e−2ᵃ| ≤ 15 and a ≥ 57, then u ≥ s+46 and either u ≥ 2a−3 or u+g ≥ 2a+34. In the original variables the latter disjunction is 2j+2a ≤ e+3 or 2j+2a+4h+30 ≤ 2e.

For e above the power, e ≡ 1 modulo 6 gives the following bounds by choosing the least L separately for each c.

| c | 3 | 5 | 9 | 11 | 15 |
|---|---:|---:|---:|---:|---:|
| Minimum u−s | 51 | 48 | 47 | 46 | 47 |

The general height inequality, cost bound and Erdős 1052 remain open.

## Proof of the upper-side restriction

Assume both alternatives fail. Use the [Ginger record](../ginger/GingerData.lean), including 2m=u+g and 2^(m−2)<q<2ᵐ. We have s=a, r=u−a with 3 ≤ r ≤ a−5 by oddness of u, and m+L ≤ a+20. Put V=2^⌊(u+3)/2⌋. The signed equation yields k ≤ 2ʳ. With Δ=2ʳ−k and Z=cΔ, [IndigoEquation](IndigoEquation.lean) and [IndigoBounds](IndigoBounds.lean) give

    q ± V + ck = 2ᵃΔ + 3,
    q ≡ 3+Z modulo 2ʳ,
    2ᵃ < q,     (Δ−1)2ᵃ ≤ q ≤ (Δ+1)2ᵃ.

Here V ≤ 2^(a−1), ck ≤ 15·2^(a−5), and Δ ≡ Z ≡ 2 modulo 4. Thus Δ ≤ 2^(m−a), Z < 2²⁰ and r ≥ 14. [IndigoRows](IndigoRows.lean) uses 2m ≤ 2a+r−12 to refine these bounds at smaller r.

| r | w with Z < 2ʷ | test width W | Δ cap | prefixes | Z after digit test |
|---|---:|---:|---:|---:|---:|
| 14–23 | 9 | 14 | 32 | 10 | 6 |
| 24–25 | 10 | 24 | 64 | 14 | 4 |
| 26–35 | 15 | 26 | 2048 | 69 | 13 |
| 36 | 16 | 36 | 4096 | 95 | 9 |
| ≥37 | 20 | 37 | 1048576 | 345 | 15 |

[IndigoCheck](IndigoCheck.lean) uses only kernel reduction. The first w bits of d recover q modulo 2ʷ, hence Z. The inverse of 3+Z modulo 2ᵂ must give legal digits for d. The proof checks the guessed inverses by multiplication and uses [IndigoWord](IndigoWord.lean) and [IndigoTrial](IndigoTrial.lean) to establish completeness. For every surviving Z, [IndigoCRT](IndigoCRT.lean) applies the tests on c, a modulo 4 and u modulo 8. In particular Δ plus the Xenon residue of k must agree with 2ʳ modulo 120. As h is odd, 2(m−a) ≡ u+e−2a modulo 8.

[IndigoWidth](IndigoWidth.lean) combines this residue with the two bounds on q to leave exactly the following possibilities in the finite test.

| Δ | m−a | Lower and upper bounds on q / 2ᵃ |
|---:|---:|---|
| 18 | 5 | [17,18] |
| 54 | 7 | [53,55] |
| 274 | 9 | [273,275] |
| 11962 | 15 | [11961,11963] |

The first case has c=15 so e ≡ 7 modulo 8. Its sign improves 19 to 18. All four intervals lie in the range excluded by [indigo_middle](IndigoBand.lean), where 5·2^(m−2)+4 ≤ 4q ≤ 9·2^(m−2). In the small branch of the earlier Lantana interval, 16D < 17·2^(j−h) gives 4D² ≤ 5·(2^(j−h))² for D=2ʲ−d. This improves the previous lower threshold from 3/2 to 5/4 and covers the last row. [IndigoAbove](IndigoAbove.lean) assembles the contradiction.

## Checks

In the complete archive run `python3 -B check.py` in this folder. It enumerates all Z ≡ 6 modulo 8 below each cutoff and compares the results to enumeration by prefix. It recomputes k by separate calculations modulo 8 and 15, checks the widths and excluded interval and verifies the offset table.

For Lean 4.33.1, use `bash replay.sh /absolute/empty/directory` with Hyssop and its dependencies on LEAN_PATH. The recorded replays start with separate empty output directories and prebuilt portable and original dependencies. Use `bash verify-all.sh` with the matching Mathlib for the full portable rebuild. The supplement contains Indigo alone.
