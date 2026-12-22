# Cassia | The height inequality through exponent 524287

[**cassia_height**](CassiaPointwise.lean) proves under the [restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d` that

    e < 524288    implies    4h + ⌊log₂ e⌋ ≤ e + 15.

Here e = v₂(n), j = ⌊log₂ d⌋+1 and h is the least odd integer at least j−⌊log₂(2ʲ−d)⌋. In particular d > 1 divides 2ᵉ+1, 3 does not divide d, and the ordinary forest of d has zero odd cost. The theorem allows every width and both prime and composite e. It quadruples the [Basil](../basil/README.md) cutoff.

The proof also shows that a failure with 4h = e+1 requires h ≥ 131073, even beyond this interval. The unrestricted logarithmic estimate, cost bound and Erdős 1052 remain open.

## Why the table covers every case

[Iris](../iris/IrisCandidate.lean) forces 4h = e+1 for a failure with e < 524288. By Basil we only need 131072 ≤ e < 524288. Consequently 32769 ≤ h ≤ 131072 and h ≡ 41 or 53 modulo 60. [Camellia](../camellia/CamelliaDecode.lean) and [Gardenia](../gardenia/GardeniaEquality.lean) require that h and the three labels 2ʰ−1, 2·2ʰ−3 and 4·2ʰ−7 are all prime.

[CassiaCover](CassiaCover.lean) proves that the heights are covered by

    h = 32801 + 60⌊z/2⌋ + 12(z mod 2),    0 ≤ z < 3276.

Six blocks of 546 rows each contain 46-bit entries. The upper three bits identify an exclusion, and the other 43 bits can hold a divisor. [CassiaCheck](CassiaCheck.lean) proves the interpretation of each verified block. [CassiaTrial](CassiaTrial.lean) shows that a successful row contradicts a failure of the inequality.

| Tag | Reason for exclusion | Rows |
|---|---|---:|
| 0 | Proper divisor of 2ʰ−1 | 27 |
| 1 | Proper divisor of 2·2ʰ−3 | 281 |
| 2 | Proper divisor of 4·2ʰ−7 | 228 |
| 3 | Proper divisor of h | 2163 |
| 4 | 7 divides e, excluded by [Reed](../reed/ReedData.lean) | 173 |
| 5 | A divisor of e is 2 modulo 3 | 392 |
| 6 | A divisor of 2ᵉ+1 is 2 modulo 3 | 9 |
| 7 | A chain of prime divisors leads to a contradiction | 3 |

Tag 5 uses [cassia_index_residue](CassiaSeed.lean). Such a divisor would have a prime factor congruent to 2 modulo 3, while every prime factor of e is 1 modulo 6 by FiveNoFive.index_one_mod_six. Tag 6 uses FiveNoFive.binary_divisor_residue directly. At h = 87221, e = 348883, the integer 6347596839449 divides 2ᵉ+1 and is 2 modulo 3. This resolves the last outstanding height from [Basil's plan](../basil/NEXT.md).

## The three chains

The first prime divides 2ᵉ+1, so it divides n. Each arrow p → q means q divides p+1. Here every p with an outgoing arrow exceeds 79 and lies outside S. It occurs to exponent one in n. Unitary perfection gives p+1 ∣ 2n, and q is odd, so q divides n. [CassiaSeed](CassiaSeed.lean) proves these two steps.

| h | Prime divisors of n | Contradiction |
|---:|---|---|
| 53813 | 174763 → 43691 | The last prime is 2 modulo 3 and outside S |
| 71741 | 1753 → 877 → 439 → 5 | 5 cannot divide n |
| 109073 | 353647013617 → 176823506809 → 5 | 5 cannot divide n |

[CassiaShort](CassiaShort.lean) covers the first two. [CassiaLong](CassiaLong.lean) uses the project's FermatIndexClosure.prime_certificate for both large primes. The prime factors of each predecessor p−1 are 2, 3, 13, 433 and 436291. The certificates use bases 5 and 7 respectively.

## Verification

All 13 modules and 23 theorem reports are checked by [audit.py](audit.py). The allowed axioms are propext, Classical.choice and Quot.sound. The table is checked by Lean kernel reduction. [check.py](check.py) independently reconstructs the table using [Basil's scan](../basil/explore.py), verifies the divisors and chains, and compares every block. The Lean proofs depend only on their checked certificates and imports.

Two empty replay directories use separate prebuilt portable and original dependencies. For a full replay use Lean 4.33.1 with built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/cassia/verify-all.sh` from the extracted complete archive root. The optional original route needs `CAMELLIA_FULL_UPSTREAM=1` and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.
