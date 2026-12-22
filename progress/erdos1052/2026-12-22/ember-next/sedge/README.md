# Sedge | A bound for every factor of an exceptional exponent

Work in the restricted five-prime case of Erdős 1052 with [FiveNoFive.Data and CamelliaFree](../camellia/README.md). Thus d > 1 divides 2^e+1, is coprime to 3 and has zero odd cost in the indicated forest. Use

    e = v₂(n)       j = ⌊log₂ d⌋+1       s = ⌊log₂ e⌋
    u = |e−2j|      w = max(u,s).

Write h for the least odd integer at least j−⌊log₂(2^j−d)⌋. An [exceptional pair](../poppy/PoppyData.lean) (e,d) has such a witness and fails the target 4h+s ≤ e+15.

## Main result

Every divisor p > 1 of an exceptional e must satisfy

    e ≤ 14p²w,        e < 392p⁴s.

The [first inequality](SedgeData.lean) uses the actual width. The [second](SedgeRange.lean) is independent of d. For any fixed p > 1, this excludes all sufficiently large multiples of p. When e ≤ 2j+s the first bound gives e ≤ 14p²s. The [height theorems](SedgeHeight.lean) state corresponding sufficient conditions directly for the original data.

## Additional results with the original index classification

[FactorGrowth](FactorGrowth.lean) imports the project's FiveNoFiveSmallIndexSupport. Let a be the least prime factor of an exceptional exponent. [FactorCount](FactorCount.lean) proves e < a⁶ for every exception and e < a⁵ for e ≥ 2^75. In particular e has at most five prime factors counted with multiplicity, and at most four above that threshold.

[FactorConsequences](FactorConsequences.lean) sharpens the description.

| Hypothesis | Necessary form of an exceptional e |
|---|---|
| e < 3,530,899 | Prime, with no width hypothesis |
| 4e ≤ 8j+27s | Prime or a product of two primes |
| 5e ≤ 10j+31s+60, the widest [Quill](../quill/README.md) counting range | Prime or a product of two primes |
| e ≤ 2j+s+2 | A product of two primes |
| e < 2j and e < 2^61 | A product of two distinct primes p < r with r ≤ 14ps |

For every two-prime alternative e = pr here, p ≤ r, p ≥ 1777 and r ≥ 1987. Thus the target holds for every composite e < 1777·1987, and for **every** e below that same strict cutoff in the range e ≤ 2j+s+2. The table gives necessary conditions. Existence of exceptions, the unrestricted estimate, the cost bound and Erdős 1052 remain open.

### Why the factor counts improve

[Reed](../reed/README.md) rules out 7. The classification then gives a ≥ 1777 and excludes 1777² as a divisor of e. If e = ar with r > 1, the least prime factor t of r satisfies t ≥ max(a,1987). This alone proves the composite cutoff.

If a⁵ ≤ e, the width-free bound gives a < 392s and e ≤ (392s)⁵. For s ≥ 75 this contradicts 2^s ≤ e. If a⁶ ≤ e, we also get a² < 392s with s < 75, impossible since a ≥ 1777.

In either counting range, suppose r were composite. Then r ≥ t² and e ≥ 1777·1987² > 2^32. At s ≥ 32 both ranges imply 4u ≤ 27s using the upper-side bound from Poppy. Keeping the exact constant from the lift yields [r ≤ 62sa](FactorShape.lean). Thus 1987 ≤ t ≤ 62s and e ≤ (62s)³. Now s ≥ 33 and (62s)³ < 2^s, a contradiction. The two exponential comparisons are proved by induction. Jade excludes prime e in the near range. On the upper side Nerine excludes prime squares below 2^61.

## The numerical lift

The independent [numerical theorem](SedgeNumeric.lean) takes natural numbers with 1 ≤ B,q ≤ M, R² = BT, N ≥ max(2,2n), H ≥ max(1024M⁴,16N⁴), b ∈ {0,1}, 4k = 2n+4+2b, and an integer x satisfying

    x²+4B = 4qRT^n+q²,       T+1 ∣ x+q+2RT^n.

It proves T ≤ H^(9k). Write U = T+1, σ = (−1)^n, Z = (2σR−q)x, C = q²+4B, D = Z−C, A = Z²−C². The [given residue](SedgeIdentity.lean) implies U ∣ D, hence U ∣ A.

For an integer α, [SedgeBox](SedgeBox.lean) with bound f supplies a representative z of αR^b U^i modulo U^k for every i ≥ 0 and b ∈ {0,1}, with

    N^i |z| ≤ f N^(k−1) R U^(k−1).

The shift by U helps absorb each multiplication by T = U−1. Multiplication by T^n increases f by at most a factor of 2 because 2n ≤ N. Multiplication by R costs at most 2B using R² = B(U−1). Expanding A via the square equation now gives a [multiplier bound](SedgeCost.lean) L = 550M⁴.

Since A = D²+2CD, the [recurrence](SedgeRecurrence.lean)

    2C A^j D^i = A^(j+1) D^(i−1) − A^j D^(i+1)      (i > 0)

gives the bound H^r L^j for (2C)^r A^j D^i whenever r+i+2j ≥ 2k. At r = 0 the product vanishes modulo U^k. At i = 0 the multiplier bound suffices. Set r = 2k−1, i = 1 and j = 0 and add back (2C)^r C. Choosing the optional factor R^b yields a [representative](SedgeApply.lean) of V = (2C)^r Z R^b with

    |z| ≤ H^(2k) N^(k−1) R U^(k−1).

If T > H^(9k), then R ≥ 4M. The [choice of b](SedgeWeight.lean) makes T^(4k−1) ≤ |ZR^b|⁴ ≤ 2025M⁷ T^(4k−1). Combining the size estimates gives

    |z|⁴ ≤ H^(9k) T^(4k−2),       (2|V|)⁴ ≤ H^(9k) T^(4k−1).

Consequently |z| < |V| and |V|+|z| < U^k. This [contradicts the congruence](SedgeLarge.lean).

### Transfer to exceptional pairs

Write e = pv. The [index restrictions](SedgeIndex.lean) and Reed give p = 2n+1 ≥ 13 even for composite p. Take

    T = 2^v,    B = 2^u,    R = 2^((u+v)/2),    M = 2^w,
    N = p,      H = 1024M⁴, b = n mod 2,         k = ⌊(n+1)/2⌋+1.

The Poppy equations give the square and q ≤ M. The same complementary divisor as in Reed gives the residue because d is prime and d > T+1. The [transfer](SedgeData.lean) gives v ≤ (10+4w)9k. With 9k ≤ 3p and w ≥ 16 we get e ≤ 14p²w. Gardenia gives w² < 2es. Square the first bound and cancel e to obtain e < 392p⁴s.

## Verification

This stage contains 23 core modules with 48 theorem reports and four original-only modules with 16 reports. The core was rebuilt in separate empty directories against both sets of prebuilt dependencies. The original-only modules were compiled twice on the original route. The saved reports are checked by [audit.py](audit.py) and [factor-audit.py](factor-audit.py).

For a full replay use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/sedge/verify-all.sh` from the complete archive root. For the original route use `CAMELLIA_FULL_UPSTREAM=1` and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport on `LEAN_PATH`. This route also checks Reed's optional corollaries. See [NEXT](NEXT.md) for open directions.
