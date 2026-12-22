# Jasmine | All-width bounds for eight residue classes

Under the [Camellia hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`, write e = v₂(n), s = ⌊log₂ e⌋ and j = the bit length of d. The height h is the least odd integer at least j−⌊log₂(2ʲ−d)⌋. Set g = e+4−4h.

## The result

[JasminePointwise](JasminePointwise.lean) proves **4h+s ≤ e+15 for all e < 524599**, extending [Cassia](../cassia/README.md). [JasmineRange](JasmineRange.lean) proves the stronger cutoffs below. They apply at every width and allow prime and composite exponents.

| e modulo 16 | Extra condition | First possible g | Target proved for |
|---:|---|---:|---:|
| 1 | | 33 | e < 2⁴⁵ |
| 3 | e modulo 240 is 163 or 211 | 3 | e < 524599 |
| 3 | all other residues | 19 | e < 2³¹ |
| 5 | | 21 | e < 2³³ |
| 7 | | 7 | e < 524599 |
| 9 | | 9 | e < 2²¹ |
| 11 | | 27 | e < 2³⁹ |
| 13 | | 13 | e < 2²⁵ |
| 15 | | 15 | e < 2²⁷ |

[JasmineFive](JasmineFive.lean) narrows the remaining possibilities below 2²¹.

| e modulo 240 | Required height | Required phase |
|---|---|---|
| 163, 211 | 4h = e+1 | h ≡ 5 modulo 12 |
| 7, 151, 199 | 4h = e−3 | h ≡ 1 modulo 12 |

The first exponent left by the small interval check is **524599** with h = 131149. Both are prime. Whether a witness exists there remains unresolved. These are necessary conditions. The unrestricted height inequality, the cost estimate and Erdős 1052 remain open.

## How the residue restriction works

Suppose 4h+s > e+15. [Gardenia](../gardenia/GardeniaData.lean) gives 3 ≤ g ≤ s−12 and g ≢ 2 modulo 3. [JasminePhase](JasminePhase.lean) isolates a leading-digit argument that appeared inside [Endive](../endive/EndiveHigh.lean) and [Fennel](../fennel/FennelHigh.lean). It applies on both sides of e = 2j.

With a = j−h and D = 2ʲ−d, we have 2ᵃ ≤ D < 2·2ᵃ. Consequently ⌊(d−1)/2ᵃ⌋ = 2ʰ−2. The Ivy prefix restriction allows only residues 0, 1, 3 and 7 modulo 15. Since h is odd, h ≡ 3 modulo 4 would give 6. Thus **h ≡ 1 modulo 4** and **g ≡ e modulo 16**. At g = 3, [Iris](../iris/IrisCandidate.lean) also forces e modulo 240 to be 163 or 211.

[JasmineGap](JasmineGap.lean) chooses the least gap G allowed by these tests. Each additional candidate increases G by 16 if G ≡ 0 modulo 3 or by 32 if G ≡ 1 modulo 3. Every pair of steps adds 48. The exceptional exponent must satisfy e ≥ 2^(G+12).

## Rejecting further candidate gaps

For a proposed G, put H = ⌊(e+4−G)/4⌋. The project requires both H and 2ᴴ−1 prime. If G = 3 it also requires 2·2ᴴ−3 and 4·2ᴴ−7 prime. [jasmine_sieve](JasmineSieve.lean) permits exclusion of any initial segment by failure of these conditions. [JasmineSteps](JasmineSteps.lean) provides rejection lemmas for proper divisors of H and 2ᴴ−1. [JasmineExamples](JasmineExamples.lean) gives the following applications, with conditions cumulative within each group.

| Initial condition | Additional conditions | G excluded | Proper divisor of H | Target proved for |
|---|---|---:|---:|---:|
| e ≡ 23 mod 80 | | 7 | 5 | e < 2⁵¹ |
| e ≡ 23 mod 80 | e ≡ 2 mod 11 | 39 | 11 | e < 2⁶⁷ |
| e ≡ 23 mod 80 | e ≡ 2 mod 11, e ≡ 12 mod 13 | 55 | 13 | e < 2⁹⁹ |
| e ≡ 49 mod 80 | | 33 | 5 | e < 2⁶¹ |
| e ≡ 49 mod 80 | e ≡ 3 mod 7 | 49 | 7 | e < 2⁹³ |

## Verification

The complete archive contains [check.py](check.py). Run `python3 -B check.py` to compare the candidate formula with direct height checks for a full residue period, check 24 consecutive gaps per class, verify the examples and reconstruct the nine exclusions between 524288 and 524598. Seven heights have small proper divisors. The other two exponents have divisors 29 and 5 respectively, contrary to [cassia_index_residue](../cassia/CassiaSeed.lean).

For Lean 4.33.1 run `bash replay.sh /absolute/empty/directory` with Indigo and dependencies on LEAN_PATH. The recorded replays use separate output directories with portable and original prebuilt dependencies. Run `bash verify-all.sh` with matching Mathlib to rebuild the full portable tree. The supplement contains only Jasmine. See [the results through Indigo](../indigo/RESULTS.md) for earlier bounds and special cases.
