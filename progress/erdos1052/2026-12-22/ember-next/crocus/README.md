# Crocus | How long can a block of digits repeat?

Use the [Camellia hypotheses](../camellia/README.md). Set e = v₂(n), s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d, ℓ = j−h, u = |e−2j| and D = 2ʲ−d. A failure means e+15 < 4h+s.

## Result

For **each of d, d−1 and D**, take any v consecutive digits among its low ℓ bits. Number the bits from zero, starting at the units digit. A positive integer p is a period if the digits p places apart agree whenever both are in this segment. This definition includes a last partial repeat.

At a failure, [crocus_period](CrocusResult.lean) gives both inequalities

    5v ≤ ℓ + 6(u+s+2p+6) + 2,
    125v < 7e + 300p.

Thus [crocus_mismatch](CrocusResult.lean) finds a mismatched pair in every segment with v ≥ e/16 and p ≤ e/370, and also with v ≥ e/17 and p ≤ e/850. This applies at every starting position and to prime and composite e alike. For instance a single run of identical digits with 125v ≥ 7e+300 proves the height estimate by taking p = 1. The direct statement is [crocus_height](CrocusResult.lean). Irregular digit sequences remain possible. The height estimate, the cost bound and Erdős 1052 remain open.

## A stronger signed congruence

Let a be the starting position and a+v ≤ ℓ. In [crocus_failure](CrocusFailure.lean) the two inequalities hold whenever there are integers W and T with

    1 ≤ W ≤ 2ᵖ,   W odd,   |T| ≤ 2^(a+p),   WD ≡ T modulo 2^(a+v).

To see how this includes periodicity in a number x, put y = ⌊x/2ᵃ⌋, W = 2ᵖ−1, z = y mod 2ᵖ and T = W(x mod 2ᵃ)−2ᵃz. Then Wx−T = 2^(a+p)(y−⌊y/2ᵖ⌋). The [agreement of the bits](CrocusPeriod.lean) supplies the remaining power of two. For x = d or d−1 use −T or −W−T respectively as the remainder for WD. [Both remainders](CrocusRemainder.lean) obey the same size bound.

## Proof of the congruence estimate

[Dill](../dill/DillData.lean) and [the two possible widths](CrocusSide.lean) give

    MD²+qD+C = q·2ʲ,   M=2ˡ,   MC=2ᵘ,   q odd,   q² ≤ 2^(u+s).
    2^ℓ ≤ D < 2^(ℓ+2),   4ℓ ≤ 2j+u+s.

Put R = u+s+2p+6. Suppose 5v > ℓ+6R+2. Then v > R. Write WD = 2ᵇH+T with H positive and odd. [Removing the power of two](CrocusStrip.lean) gives a+v ≤ b ≤ ℓ+p+3 < j. Write K = 2^(l+b), Q = W²q, X = 2MT+Wq, Δ = W²(q²−4MC). [Normalization](CrocusNormalize.lean) gives an integer Y such that

    2ᵇY = MT²+WqT+W²C,
    2^(l+2b)H² + 2ᵇ(XH+Y) = 2ʲQ,   X² = Δ+4KY.

X and Y are odd. We have [Q, |Δ| ≤ 2ᴿ](CrocusBase.lean) and [the estimates](CrocusEstimate.lean)

    2ᵇ|Y| ≤ 2^(2a+R),   2ᵇ|XH+Y| ≤ 2^(ℓ+a+R),   |Δ| < X+4KH.

If XH+Y vanished, then Δ = X(X+4KH) would contradict the last inequality. When j ≤ l+2b, divisibility gives j ≤ ℓ+a+R. Together with 4ℓ ≤ 2j+R and a+v ≤ ℓ this implies 2v ≤ 3R, ruling out this case.

Otherwise set i = l+b, w = j−l−2b, Z = Q·2ʷ−H². Now Z is odd, KZ = XH+Y and 2^(2b)|Z| ≤ 2^(ℓ+a+R). This is the signed extension of [Zinnia](../zinnia/README.md). For A = Y²+ΔZ, [the identity](CrocusIdentity.lean) is

    A − Q·2ʷΔ = K(4Q·2ʷY − KZ² − 2YZ).

The right side has exactly i+1 factors of two. Its bracket is 2 modulo 4.

* If A ≠ 0, put J = max(4a,ℓ+a). Then 2^(2b)|A| ≤ 2^(J+2R+1) and min(i+1,w)+2b ≤ J+2R+1. Bounding the full difference and using its exact order gives [3b ≤ J+4R+2](CrocusNonzero.lean).
* If A = 0, parity forces w = i+1. Then [K(Z²−8QY) = 2(QΔ−YZ)](CrocusCancel.lean) is nonzero. Taking absolute values gives 4b ≤ 3a+ℓ+2R+2 or b ≤ 2R+2.

Together with b ≤ 2a+R and 2b ≤ ℓ+a+R these give 5v ≤ ℓ+6R+2. Finally [Jasmine](../jasmine/JasminePointwise.lean) and [Iris](../iris/IrisCandidate.lean) supply e ≥ 524599 and 223u < e. With 16384s ≤ e they yield the second inequality.

## Verification

Lean 4.33.1, 16 modules and 37 theorem reports. The two stage replays use empty output directories and prebuilt portable and original dependencies. For a cumulative replay see [Camellia](../camellia/README.md) and run `bash ember-next/crocus/verify-all.sh` from the archive root. Run `python3 -B check.py` here for independent tests of 275,968 determinants, 646 exact cancellations, all 103,680 choices of an eight-bit number, a segment and a period from 1 to 9, and 2,012 endpoints of exponent ranges.
