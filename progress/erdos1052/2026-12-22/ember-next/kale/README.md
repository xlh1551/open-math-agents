# Three binary blocks exclude a small signed inverse

## Pointwise result

Let d > 0 and suppose d−1 can be built from zero by appending a zero or four ones in binary. Let u ≥ 39, w+w = u+3, B = 2ᵘ, V = 2ʷ, 256q < B and

    Bd²+1 ≡ dq   (mod 2ʲ).

Take any nonzero integer P, write a = ⌊log₂ |P|⌋ and let X be either V or −V. [kale_inverse](KaleInverse.lean) proves that

    P(q+X) ≡ 1   (mod 2^μ)

is impossible if μ ≤ u, 2μ ≤ j and u+w+4a+9 ≤ 2μ. The bound on a grows with precision. The theorem uses no primality hypothesis.

## Application to the height question

Under [the usual assumptions](../camellia/README.md), write e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋, u = e−2j and g = e+4−4h. Assume e is prime and 4h+s > e+15. For **any** positive odd A and integer c with Ae ≡ c modulo 2ˢ, the [Ginger record](../ginger/GingerData.lean) has

    (3A−ck) divides A    ⇒    4s < 3u+8⌊log₂ A⌋+21.

The divisibility is in the integers. This is the case of an integral ratio A/(3A−ck). [KaleRecord](KaleRecord.lean) obtains q+X+ek = 3+B with |X| = V and 256q < B. For P = A/(3A−ck), [KaleRatio](KaleRatio.lean) gives P(q+X) ≡ 1 modulo 2ˢ by cancellation of odd A. Also 0 < |P| ≤ A. The pointwise theorem with μ = s now proves the displayed restriction.

If u+g ≤ 2s+12, [kale_prime](KalePrime.lean) computes k from e and u alone. Set v = 2^⌊(u+3)/2⌋. Use t = 3+2ᵘ−v when e is 1 or 7 modulo eight, and t = 3+2ᵘ+v otherwise. Then k = ⌊(t−gingerQ(e,u))/e⌋. In particular, [kale_height](KalePrime.lean) proves 4h+s ≤ e+15 if the divisibility test holds for this computed k, u ≤ s+24 and 3u+8⌊log₂ A⌋+21 ≤ 4s. The use of this formula is justified by g+12 ≤ s on failure. Nonintegral ratios, the unrestricted height estimate, the cost bound and Erdős 1052 remain open in general.

## Why three blocks suffice

Let T = P(q+X)−1 and H = 2ᵃ. The [three approximations](KalePolynomial.lean) are

    S₁ = P + P²X
    S₂ = S₁ + P(9P²B−T)
    S₃ = S₂ + P²X(11P²B−2T).

The [residual identity](KaleRemainder.lean) uses X² = 8B and 2^μ dividing B and T. It proves the multiplied quadratic at S₃ modulo 2^(2μ). Subtracting the equation at d permits [cancellation of an odd factor](KaleLift.lean). [KalePrecision](KalePrecision.lean) gives d ≡ Sᵢ at precisions μ, μ+w and 2μ respectively. These cover 17 bits of d−1 starting at the powers of two

    D₁ = VH²/256,     D₂ = BH³/256,     D₃ = BVH⁴/256.

Let n = ⌊256|P|/H⌋, so 256 ≤ n ≤ 511. For each row in the following table, put z = σ⌊(Sᵢ−1)/Dᵢ⌋.

| Block | σ | k | l | E |
|---|---|---|---|---|
| 1 | sign X | 1 | 2 | 2 |
| 2 | sign P | 9 | 3 | 6 |
| 3 | sign X | 11 | 4 | 18 |

[The error bounds](KaleErrors.lean) and [integer rounding](KaleQuotient.lean) put z between ⌊knˡ/256^(l−1)⌋−E and ⌊k(n+1)ˡ/256^(l−1)⌋+E inclusive. For the second block the X terms cancel exactly in S₂ = 9P³B−P²q+2P. For the last block use |S₂−1| ≤ 10|P|³B, |T| ≤ |P|(q+V)+1 and the [size estimates](KaleEstimates.lean).

The 17-bit residue of σz must avoid the internal patterns 010, 0110 and 01110. [KaleWord](KaleWord.lean) derives these tests by taking eight-bit windows and discarding extra context. [KaleTable](KaleTable.lean) combines eight checks covering all signs and n by kernel reduction. The checks are split across [North](KaleNorth.lean), [East](KaleEast.lean), [South](KaleSouth.lean) and [West](KaleWest.lean) to limit memory use. [KaleJoin](KaleJoin.lean) and [KaleCut](KaleCut.lean) connect the table to d. Of 1,024 rows, 188 survive the first block, 26 the second and none the third.

## Verification

Run `python3 -B check.py` to reproduce the counts and 3,506 additional synthetic quadratic lifts. The first forbidden block was respectively 1, 2 and 3 in 1,885, 1,567 and 54 lifts. These arithmetic tests illustrate the obstruction independently of the proof. For a fresh stage check use `bash replay.sh /absolute/path/to/fresh/scratch` with prebuilt dependencies on LEAN_PATH. The two stage replays cover 22 modules and 58 reports using Lean 4.33.1. The cumulative source archive supports a portable rebuild with `bash verify-all.sh`.
