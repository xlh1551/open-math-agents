# A two-sided test from the exponent alone

Use [the standing assumptions](../camellia/README.md) and let e = v₂(n), j = bayWidth d, h = bayHeight d and s = ⌊log₂ e⌋. Suppose that for some integer r,

    2^⌊e/2⌋ ≡ r (mod e),    |r| ≤ 180.

Then [freesia_result](FreesiaResult.lean) proves **4h+s ≤ e+15** in either of these ranges.

- e ≤ 2j+s.
- e ≤ 2j+s+2 if e ≢ 1 modulo 4 or r is even.

The conclusion covers composite exponents passing the base-2 Euler test with either sign. For prime e there are [stronger existing bounds](../jade/README.md). No result here requires e to be prime.

## Proof

[Elder](../elder/README.md) handles 2j > e. Equality is impossible because e is odd. For e > 2j write u = e−2j = 2v+1, B = 2ᵘ and Q = 1+2(2ᵛ−r)². A failure gives a positive integer q with

    q ≡ Q (mod e),    Bd²+1 ≡ dq (mod 2ʲ),    q ≠ B+1.

The first congruence comes from [the partner identity](FreesiaResidue.lean), using d ≡ 1 modulo e. The other facts come from [the lower side of the forest calculation](FreesiaData.lean). Also d−1 consists of zero bits and blocks of four ones.

**First exclude exact equality q = Q for all v.** For 0 ≤ v ≤ 28, [the kernel checks](FreesiaFinite.lean) exclude all 29 × 361 pairs. There are 36 cases of Q = B+1. For the other 10,433, every legal digit prefix violates the quadratic congruence within 42 steps. For v ≥ 29 the [reduction modulo 2³¹](FreesiaLong.lean) gives

    (1+2r²)d ≡ 1 (mod 2³¹).

Here r = 0 would already give q = B+1. The [single table](FreesiaClip.lean) covers 1 ≤ |r| ≤ 180 in 20 steps. Each prefix is tested modulo the gcd of its own modulus and 2³¹. This prevents a step adding four ones from using any digits beyond the available precision.

**Then count the possible multiples of e.** If u < s both q and Q lie below e, forcing the excluded equality. Otherwise [the general witness](FreesiaWitness.lean) records q < 2ᵐ with 2m+12 ≤ u+s. For s ≤ u ≤ s+2 this gives q < e. Also [Q < 6e](FreesiaBound.lean), with Q < 2e when u = s. Hence Q−q = ke for 1 ≤ k ≤ 5. As q ≡ 1 modulo 8 and Q ≡ 1+2r² modulo 8, [the only possibility](FreesiaMultiple.lean) is

    k = 2,    e ≡ 1 (mod 4),    r odd,    u > s.

This is a necessary condition. It leaves these boundary cases and larger lower-side gaps open.

## Verification

Run `python3 -B check.py` to reproduce the exclusions independently by lifting odd roots and taking inverses. The script also samples the size and residue arguments. With Lean 4.33.1 and prebuilt dependencies on LEAN_PATH, use `bash replay.sh /absolute/path/to/fresh/scratch`. To rebuild the portable chain from the cumulative archive use `bash verify-all.sh` with the pinned Mathlib. The local tests use prebuilt dependencies. This stage has 13 modules and 50 theorem reports.
