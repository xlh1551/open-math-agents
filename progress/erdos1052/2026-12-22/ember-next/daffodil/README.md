# Daffodil | Counting scattered digits and bounding the length of the path

The [results guide](INDEX.md) places these estimates alongside the earlier bounds and finite checks.

Assume [Camellia's restricted five-prime hypotheses](../camellia/README.md). Let e = v₂(n), s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d, ℓ = j−h, D = 2ʲ−d, u = |e−2j| and g = e+4−4h. A failure of the height estimate means 4h+s > e+15.

## Consequences at every width

At a failure the forest of d is a single path. Let N count all its labels. [DaffodilCount](DaffodilCount.lean) gives

    12e < 25N²,     e < 12g(ℓ+2−N)².

Both bounds apply to prime and composite e. [DaffodilHeight](DaffodilHeight.lean) states the direct test. A path that violates either bound proves the height estimate. Earlier [Camellia](../camellia/README.md) gave 4e < 9N², with e < 32s(ℓ+2−N)² for prime e. The new upper limit on N uses the actual gap g, which lies between 3 and s−12.

The least label is 2ʰ−1. For every other label z with cost v = v₂(z+1), [DaffodilInternal](DaffodilInternal.lean) also gives

    5v ≤ ℓ + 6(u+s) + 43,     125v < 7e + 125.

The earlier [Zinnia](../zinnia/README.md) bound can be sharper where it applies. The new limits cover both sides of 2j without an exceptional set. A path can still satisfy all these constraints. The unrestricted height estimate, original cost bound and Erdős 1052 are open.

## Both digit counts of every odd multiple

Let w(x) denote the number of ones in the binary expansion of x. For any integer p ≥ 0 and odd W with 1 ≤ W ≤ 2ᵖ, define

    L = ℓ+p+1,    m = (u+g)/2,    f = m+2p,
    U = WD,       R = 2ᴸ−U,      n = w(U),     r = w(R).

[DaffodilDigits](DaffodilDigits.lean) proves at a failure that

    2L ≤ n(n+1)+4f+2,     L ≤ 4f+3+(f+3)r+2r².

Here U and R are odd, so n+r = L+1. In L bits the number of zeros of U is r−1. The two tests can detect sparse digits at arbitrary positions. A witness W to either strict reverse inequality proves the height estimate by [daffodil_height_digits](DaffodilHeight.lean). The bounds become vacuous for large p.

## Proof

1. By [DaffodilFields](DaffodilFields.lean), the auxiliary quotient q from [Dill](../dill/DillData.lean) gives an equation MU²+QU+K = B·2ʲ where M = 2ˡ, Q = Wq is odd, K = W²C and B = W²q. The scale is j+f = l+2L, with Q ≤ 2ᶠ and 0 < K ≤ 2²ᶠ. We have 2^max(0,L−f−1) ≤ U < 2ᴸ.
2. If L > 2f+1, the positive integer δ = (QU+K)/M is at most 2^(L+f+1). Hence U²+(δ−1) = B·2^(2L−f)−1 has at least 2L−f ones. Use w(U²) ≤ n(n+1)/2 and w(δ−1) ≤ L+f+1 for the [first inequality](DaffodilData.lean). For smaller L it is automatic.
3. For the second bound suppose L > 4f+3. Put T = R mod 2ᶜ for 0 < c ≤ L and a = ⌊log₂ T⌋. Then [L−a ≤ max(f+1,2(L−c)+1)](DaffodilGap.lean). This is immediate if 2c ≤ L. Otherwise MT > 2ᶠ. Indeed, if MT ≤ 2ᶠ then MT²+K and QT are congruent and both below 2ᶜ. Equality would give (U+T)(M(U−T)+Q) = B·2ʲ. The second factor is odd, forcing 2ʲ to divide U+T despite 0 < U+T ≤ 2ᴸ < 2ʲ. See [DaffodilRoot](DaffodilRoot.lean). Thus MT(2U+T)−QU−K is positive. Its divisibility by 2^min(j,l+2c) and size below 2^(l+L+a+2) give the claimed suffix estimate.
4. The [selection](DaffodilSelect.lean) and [recovery](DaffodilRecover.lean) steps adapt [Aralia](../aralia/README.md). With b = L−f−1 and P+1 = R mod 2ᵇ, find S,V with S+2^(L+1)V = 2^(L+1)P, w(R²−S) ≤ r² and ⌊log₂ P⌋ ≤ (f+3)r+2w(V). The suffix estimate gives ⌊log₂ P⌋ ≥ L−2f−3. Crucially, [adding δ−1](DaffodilCopy.lean) gives

       R²−S+(δ−1) ≡ 2^(L+1)V + (2^(L+1)−1)   modulo 2^(L+1+b).

   The right side lies below the modulus. Thus L+1+w(V) ≤ r²+L+f+1, so w(V) ≤ r²+f. Substitution yields the [second bound](DaffodilRaw.lean).
5. With W = 1 and p = 0, Aralia's path identity w(d−1)+N = j gives n = N and r = ℓ+2−N by complementation. The raw bounds imply e ≤ 2N(N+1)+6u+3g+4 and e ≤ 10u+7g+12+2ur+2(g+6)r+8r². [DaffodilScale](DaffodilScale.lean) applies 223u < e, 2u² < (3e+u)g, 16384g ≤ e and e ≥ 524599.
6. For an internal label z with child x, [Yarrow](../yarrow/YarrowPrefix.lean) gives d+A = 2ᵃz with A < 2ᵃ. Then d+T = 2^(a+v)x where T = A+2ᵃ < 2^(a+1). Since x ≥ 2ʰ−1, [a+v ≤ ℓ](DaffodilWidth.lean). Apply [Crocus](../crocus/CrocusFailure.lean) at a+1 with length v−1, W = 1 and p = 0.

## Verification

Lean 4.33.1, 14 modules and 29 theorem reports. Two stage replays use empty output directories and prebuilt portable and original dependencies. For a cumulative replay see [Camellia](../camellia/README.md) and run `bash ember-next/daffodil/verify-all.sh` from the archive root.

Use `python3 -B check.py` for independent integer tests. These cover 12,736 small multiplier instances, 76,880 square recoveries including 1,414 nonzero subtractions, 2,962 endpoint checks of the node estimates and 449,220 internal cuts on 78,120 synthetic paths. The examples test intermediate hypotheses and do not assert existence of a unitary perfect number.
