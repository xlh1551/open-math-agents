# Rational tests for signed remainders at every surviving width

Let e, j, s and h have [their usual meanings](../camellia/README.md). Suppose a failure of 4h+s ≤ e+15 has an integer r with |r| ≤ 180 and 2^⌊e/2⌋ ≡ r modulo e. Put u = e−2j. By [Freesia](../freesia/README.md), u > s. The following tests allow composite e and impose no upper bound on u−s.

## Rational approximation

Take odd A > 0 and c ≤ 2ᴸ with Ae ≡ c modulo 2ʷ for ⌈s/2⌉ ≤ w ≤ (u+3)/2. [heather_rational](HeatherRational.lean) proves

    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 455

provided that 2^(u−s)c ≥ 4(3+2r²)A. The hypothesis on c is important. It allows [Gorse](../gorse/README.md) to give a bound on repeated windows.

Indeed u = 2v+1 with v ≥ 10. [The signed quotient](HeatherSize.lean) satisfies

    q + ek = 1 + 2(2ᵛ−r)²,    128q < 2ᵘ,    2ᵘ < 2ek < 4·2ᵘ.

The integer k is positive and [satisfies](HeatherMultiplier.lean) 2^(u−s) < 4k and k < 2^(u−s+1). Thus the assumption guarantees ck ≥ (3+2r²)A. Put C = 1+2r². Then q+ek ≡ C modulo 2ʷ, so (ck−CA)d+A is divisible by 2ʷ and ck−CA ≥ 2A. This is the input to [the window argument](HeatherGain.lean).

## Reducing the remaining case when A = 1

[heather_alternative](HeatherChoice.lean) shows that the estimate holds or **s ≥ 8224 and ck = 2r²**. For smaller s, 18⌊log₂ s⌋ ≤ 234 suffices. At larger s with ck < C+2, we must have Q = C−ck between 1 and 64801, Q ≡ 1 modulo 8, and Qd ≡ 1 modulo 2ʷ.

The [finite test](HeatherFinite.lean) reduces these 8,101 coefficients to nine. For every surviving Q > 1 the [sweep](HeatherSweep.lean) provides explicit numbers ℓ, F and p with QF+1 = 2^ℓ, p prime dividing Q, p not dividing F, and ℓp ≤ 4112. The [Saffron argument](../saffron/SaffronSweep.lean) forces a shifted quotient of d−1 plus one to be divisible by p, contradicting [the forest restriction](../saffron/SaffronAvoid.lean). The sole remaining coefficient is Q = 1.

This stage leaves the Q = 1 case open. Its general estimates are necessary conditions, with no assertion that any failure occurs.

## Verification

Run `python3 -B check.py` for direct modular inversions, a check of all eight sweep certificates and sample signed quotient inequalities. Run `bash replay.sh /absolute/path/to/fresh/scratch` with prebuilt dependencies in LEAN_PATH, or `bash verify-all.sh` with the cumulative source archive and pinned Mathlib. Local replays of the nine modules use Lean 4.33.1 and prebuilt dependencies and check 26 theorem reports.
