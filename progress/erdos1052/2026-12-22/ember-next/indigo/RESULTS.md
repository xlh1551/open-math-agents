# Where the height argument stands through Indigo

The [Camellia hypotheses](../camellia/README.md) are the restricted five-prime case `FiveNoFive.Data n S` with `CamelliaFree n S d`. The latter requires a divisor d > 1 of 2ᵉ+1, coprime to 3, whose ordinary forest has zero odd cost.

Write e = v₂(n), j = the bit length of d, s = ⌊log₂ e⌋. Let h be the least odd integer at least j−⌊log₂(2ʲ−d)⌋. Put g = e+4−4h. The intermediate goal is

    4h+s ≤ e+15.

A failure has g ≤ s−12. The argument still needs to exclude such failures outside the ranges below. The original cost bound and Erdős 1052 also remain open.

## Ranges where the goal is proved

Each row is sufficient on its own under the stated hypotheses.

| Condition | Proof |
|---|---|
| e < 524288 | [Cassia](../cassia/CassiaPointwise.lean) |
| e < 2³⁹ and e ≤ 2j+28 | [Dill](../dill/DillEndpoint.lean) |
| e = p² with p prime, e < 2j and e < 2⁸⁵ | [Fennel](../fennel/FennelSquare.lean) |
| 7 divides e | [Reed](../reed/ReedData.lean) |
| e composite and e < 1777² | [SevenIndex](../reed/SevenIndex.lean), requiring the original index classification |

## What a failure would require

* [Quill](../quill/QuillPointwise.lean) allows at most one exceptional d at each e, even across all choices of n and S.
* [Iris](../iris/IrisCandidate.lean) and Cassia give 223|e−2j| < e. The leaf h and 2ʰ−1 are both prime by [Camellia](../camellia/CamelliaDecode.lean).
* If e < 2j, [Endive](../endive/README.md) gives 4h+2j ≤ 2e, improved to 4h+2j+10 ≤ 2e for e ≡ 1 modulo 4. For prime squares in this region it also gives 8h+s+24 ≤ 2e.
* If e is prime, u=e−2j is positive. [Ginger](../ginger/README.md) recovers q and h from e,u whenever u+g ≤ 2s+12, and d itself when u ≤ s+24. Its relative distance condition |e−2ᵃ| ≤ e/16384 forces u ≥ s+14.
* If e is prime and |e−2ᵃ| ≤ 15 for a ≥ 57, [Hyssop](../hyssop/README.md) and [Indigo](README.md) together force u ≥ s+46 and either u ≥ 2a−3 or u+g ≥ 2a+34. The two proofs give stronger constants for individual offsets.

[Anise](../anise/AniseThreshold.lean) bounds the number of exponents with g ≤ Z(e) by o(π(N)) through N for every nonnegative integer function Z(e) = o(log e). The cutoff s−12 in the present goal grows on the scale of log e, beyond that theorem's hypothesis.

## How to inspect the evidence

Follow each source link to the local Lean statement and its sibling `.audit.log`. Each folder has a module order in `modules.txt`. Replay instructions are in [Indigo](README.md). The index-dependent corollary in the last row requires the separate original build described in [Reed](../reed/README.md).
