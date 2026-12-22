# Myrtle | Two close prime factors

## The estimate

As in [Lantana](../lantana/README.md), take `FiveNoFive.Data n S`, `CamelliaFree n S d`, e = v₂(n), j = ⌊log₂ d⌋+1, h = bayHeight d and u = |e−2j|. Now suppose **e = pP for primes p < P**. Set δ = P−p. [myrtle_data](MyrtleData.lean) proves

    4h + ⌊log₂ e⌋ ≤ e + 15

under the common condition 2^(2δ) ≤ 2p and either of the two conditions below.

| Position of j | Sufficient condition |
|---|---|
| Either side of e/2 | 2^(u+δ) ≤ 2p |
| 2j ≤ e | 2^(u+3δ) ≤ 2p² |

[myrtle_log](MyrtleRange.lean) gives the corresponding bounds in terms of floor logarithms. Lantana uses the cofactor P in the exponent. Myrtle uses the gap between the two factors. For example, if e = 524341 × 524347, the odd distances covered extend through 13 on both sides and through 21 on the lower side. This illustrates only the range of the hypothesis. It makes no assertion of a candidate n or d at that exponent.

Equal factors, wider gaps and the unrestricted logarithmic estimate remain open here. The original cost target and Erdős 1052 remain open.

## Why two primes help

On failure Camellia gives d ≡ 1 modulo 120e. From e ≡ 1 modulo 6 we get 6 ∣ δ. Let B = 2ᵘ, T = 2^δ and X = 2^((u+δ+3)/2). As in [Kalmia](../kalmia/README.md), take C = 1 on the lower side and C = B on the upper side. The same q satisfies 16q² < Be and the same expansion holds modulo each prime. Fermat's theorem and the two expressions for the half exponent in [MyrtlePeriod](MyrtlePeriod.lean) give

    q + X ≡ 1 + B + 2CT             modulo p,
    Tq + X ≡ T(1+B) + 2C           modulo P.

Multiplying the first relation by PT and the second by p, [MyrtleCombine](MyrtleCombine.lean) gives L ≡ R modulo pP, where

    L = δTq + XPT + 2Cp,
    R = δT(1+B) + 2CPT² + pX.

Put A = min(C,T). Each side is a multiple of 2A. They agree modulo 3 since 3 ∣ δ and T ≡ 1 modulo 3. These facts give agreement modulo 6ApP.

The hypotheses imply T² ≤ 2p, CT ≤ 2p and BT³ ≤ 2p². For the first row of the table, the third inequality uses that u is odd while δ is even. Thus [MyrtleSize](MyrtleSize.lean) and [MyrtleProduct](MyrtleProduct.lean) yield XT ≤ 4p and 4δq ≤ XP. Now [MyrtleBounds](MyrtleBounds.lean) gives L,R < 6ApP, so they must agree exactly. On the lower side L is 0 and R is 2 modulo 4. On the upper side L < R. Either case contradicts exact equality.

## Verification

Eleven new Lean modules and 19 theorem reports passed clean replays with portable and original upstream objects. [check.py](check.py) independently tests the congruences and size bounds for 7,365 lower and 5,904 upper parameter choices and the example above. These numerical checks play no role in the proof.

For the full chain, use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/myrtle/verify-all.sh` from the archive root. Use `CAMELLIA_FULL_UPSTREAM=1` and the original upstream objects to switch to that route. See Camellia for the scope of the portable base. [NEXT.md](NEXT.md) records proof plans for later runs.
