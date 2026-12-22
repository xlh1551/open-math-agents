# Quill | At most one exceptional divisor per exponent

Fix the [Camellia hypotheses](../camellia/README.md) of the restricted case of Erdős 1052. Write e = v₂(n), j = ⌊log₂ d⌋+1, h = bayHeight d and s = ⌊log₂ e⌋. A pair (e,d) is exceptional if there is some witness n,S with `FiveNoFive.Data n S`, `CamelliaFree n S d` and

    e+15 < 4h+s.

This is [PoppyBad](../poppy/PoppyData.lean). Existence of such a pair remains open.

## Uniqueness with no width restriction

[QuillPointwise](QuillPointwise.lean) proves that for each e **at most one d is exceptional**, even across different witnesses. It also proves d² ∤ 2^e+1 for any exception. Thus projecting any [Poppy pair set](../poppy/PoppyPairs.lean) onto e preserves its exact cardinality.

Take two exceptions d,f at e, allowing d=f. Let j,k be their bit lengths, A=2^j, B=2^k, J=j+k and P=2^max(e−J,0). From [Iris](../iris/README.md) both widths have |e−2j| < e/146, and from [Nerine](../nerine/README.md) we know 32(s+3) ≤ e. Each height is at least max(e−J,0)+4. The [Lantana](../lantana/LantanaData.lean) deficit estimate (A−d)2^h ≤ 2A gives 8P(A−d) ≤ A, and similarly for f. [QuillProduct](QuillProduct.lean) combines these as

    4P(AB−df) ≤ AB,    so    3AB ≤ 4df.

If J>e then df > 2^e+1. If J≤e then PAB=2^e, and the same bound puts 2^e+1 strictly between Pdf and (P+1)df. Hence [df cannot divide 2^e+1](QuillObstruction.lean). Setting f=d rules out the square. Distinct exceptional divisors would be distinct primes by Camellia, so their product would divide 2^e+1.

## Counting the exponents

For N ≥ 1 let P now denote the number of distinct exceptional pairs with e ≤ N satisfying the indicated condition. It equals the number of distinct exponents in the same set.

| Condition | Bound | [Theorem](QuillDensity.lean) |
|---|---|---|
| e ≤ 2j+s+12 | P^18 ≤ 2^540 N^5 | quill_near |
| e ≤ 2j+6s+12 | P^36 ≤ 2^1080 N^35 | quill_six |
| 6e ≤ 12j+37s+72 | P^216 ≤ 2^6480 N^215 | quill_wide |
| 5e ≤ 10j+31s+60 | P^1225 ≤ 2^36750 N^1224 | quill_widest |

[QuillGlobal](QuillGlobal.lean) gives uniform exceptional sets for the last three rows and the integer formulation of zero density for the widest range. This range includes every upper-side case 2j>e, and extends the lower-side allowance from 17s/3+12 to 31s/5+12. The constants are large. The last bound alone improves on P ≤ N only for N > 2^36750. It says nothing about relative frequency among represented witnesses. The general height estimate, cost bound and Erdős 1052 remain open.

## Why the range increases

A child on the [path](QuillPath.lean) is 1 or a prime congruent to 1 modulo 3 and 5. In particular 17 joins 7, 11 and 13 as an excluded factor. Put L = 17017 and z = (p+1) mod L. The two steps consuming one and four bits have successors F(z) = (8509z+1) mod L and G(z) = 7445z mod L. [QuillTable](QuillTable.lean) checks a packed array of 9-bit weights in 17 chunks of 1001 entries using kernel reduction. The total weight is 776057. Each unit state satisfies

    w(z) ≥ 5,    40⁴w(z) ≥ 33·40³w(F(z)) + 33⁴w(G(z)).

The [weighted count](QuillCount.lean) and [sum over states](QuillRead.lean) give at most 776057(40/33)^m words of length m. Moving the sample origin costs five choices and four extra bits, giving at most 2^23(40/33)^m [samples](QuillSamples.lean). We reuse the [Poppy record and its uniqueness proof](../poppy/README.md). Two cumulative sums, each costing at most eight, and a single bit give 33^T P ≤ 2^30·40^T whenever m ≤ s+A and T=⌊log₂ N⌋+A.

For the widest range 5m ≤ 18s by [poppy_band](../poppy/PoppyPairs.lean), so take A=⌊13⌊log₂ N⌋/5⌋. Then 5T ≤ 18⌊log₂ N⌋. The inequality 40^245 ≤ 33^245·2^68 gives the exponent 18·68=1224 after raising the count to power 5·245. The first three rows use 40^18 ≤ 33^18·2^5.

## Verification

19 Lean modules and 69 theorem reports. The source numeral can be reproduced with `python3 -B ../poppy/next_weights.py --packed`. The two kernel checks for all rows and the total weight depend on no axioms. The generator is outside the proof.

For a full archive replay use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/quill/verify-all.sh` from the archive root. See Camellia for the scope of the portable base. Set `CAMELLIA_FULL_UPSTREAM=1` with original dependencies to use the other route.
