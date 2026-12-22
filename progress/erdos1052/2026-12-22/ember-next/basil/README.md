# Basil | The height inequality through exponent 131071

Under the [restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`, let e = v₂(n), j = ⌊log₂ d⌋+1 and h be the least odd integer at least j−⌊log₂(2ʲ−d)⌋. In particular d > 1 divides 2ᵉ+1, 3 does not divide d, and the ordinary forest of d has zero odd cost.

[**basil_height**](BasilPointwise.lean) proves

    e < 131072    implies    4h + ⌊log₂ e⌋ ≤ e + 15.

This doubles the previous [Iris](../iris/README.md) cutoff of 65536. It applies to every width j and includes composite e. The proof is independent of the optional index classification. The [Yucca](../yucca/README.md) width conditions still yield results for larger e. [Anise](../anise/README.md) bounds the frequency of small gaps. The unrestricted logarithmic estimate, the cost bound and Erdős 1052 remain open.

## Exhaustion of the new interval

Suppose the inequality fails with e < 131072. [Iris](../iris/IrisCandidate.lean) gives 65536 ≤ e, 4h = e+1 and h ≡ 41 or 53 modulo 60. [Camellia](../camellia/CamelliaDecode.lean) and [Gardenia](../gardenia/GardeniaEquality.lean) imply that h and the following three integers must all be prime.

    L₀ = 2ʰ − 1,    L₁ = 2·2ʰ − 3,    L₂ = 4·2ʰ − 7.

The possible heights are the 546 entries 16421 + 60⌊z/2⌋ + 12(z mod 2) for 0 ≤ z < 546. [basil_index](BasilSieve.lean) proves coverage. Each 36-bit entry in the [table](BasilTable.lean) has a 3-bit tag and a 33-bit field for a divisor. Lean checks the whole table by kernel reduction.

| Tag | Reason for exclusion | Rows |
|---|---|---:|
| 3 | A proper divisor of h | 346 |
| 0 | A proper divisor of L₀ | 6 |
| 1 | A proper divisor of L₁ | 98 |
| 2 | A proper divisor of L₂ | 86 |
| 5 | A failed Fermat congruence for L₁ | 10 |

For the first four tags [gardenia_trial](../gardenia/GardeniaSieve.lean) needs only a divisor strictly between one and the candidate. Two particularly large divisors of L₀ are 4585110287 for h = 23993 and 148844273 for h = 25913.

## Checking the last ten heights

Set p = L₁. If p were prime then 2^(p−1) ≡ 1 modulo p. Since 2^(h+1) = p−1+4, the residue of 2^(2^(h+1)) modulo p would be 16. We have p > 16.

[An iteration in blocks of 128](BasilPower.lean) starts at 2 and squares modulo p exactly h+1 times. Lean proves that its output is below p and congruent to the required power. Thus [basil_fermat](BasilFermat.lean) gives literal equality to 16 if p is prime. To disprove equality we compare the final output modulo 1000003 with 16. No primality condition on 1000003 is needed.

| Lean checks | Heights h | Final residues reduced modulo 1000003 |
|---|---|---|
| [First](BasilFirst.lean) | 17393, 18461 | 543537, 159009 |
| [Next](BasilNext.lean) | 20261, 22961 | 165171, 525855 |
| [Middle](BasilMiddle.lean) | 23741, 24113 | 750296, 364557 |
| [Later](BasilLater.lean) | 24953, 25841 | 392587, 106890 |
| [Last](BasilLast.lean) | 29873, 31541 | 786841, 216733 |

The Lean statements check the inequalities with 16 by kernel reduction. [check.py](check.py) independently reconstructs all 546 table entries and computes the displayed residues using 2^(h+1) ≡ 3 modulo p to reduce the intermediate squares. No Python output is used as a proof premise.

## Verification

Ten modules give 24 theorem reports. [audit.py](audit.py) checks names and axiom lists, allowing only propext, Classical.choice and Quot.sound. Separate portable and original replays start from empty directories with prebuilt dependencies. The proof imports AniseThreshold for continuity of the replay chain. Its mathematical inputs are the earlier Camellia, Gardenia and Iris statements and the arithmetic certificates here.

For a complete replay use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/basil/verify-all.sh` from the extracted complete archive root. The optional original route needs `CAMELLIA_FULL_UPSTREAM=1` and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.

[Next steps](NEXT.md) and [explore.py](explore.py) give exploratory checks for the larger interval.
