# Ylang | Exceptions in every arithmetic progression

Fix nonnegative E and positive D. Count positions 0 ≤ i < N where e = E+Di is prime and for some d the restricted [Camellia](../camellia/README.md) hypotheses hold with

    e + 15 < 4h + s,      e ≤ 2j + s + b.

Here j is the bit length of d, h = bayHeight d, s = ⌊log₂ e⌋, and b is a nonnegative integer. [YlangBad](YlangRow.lean) uses [PoppyBad](../poppy/PoppyData.lean), so a position counts once even if it has different witnesses. Write P for this count.

## Bounds

[Arbitrary lengths](YlangLength.lean) with N ≥ 1 satisfy the following estimates.

| Allowance b | Bound | Lean |
|---|---|---|
| Any b | P¹⁸ ≤ 2^(18(52+b)+5) N⁵ | ylang_short |
| 3b ≤ 2⌊log₂ N⌋ | P¹⁸ ≤ 2^953 N¹⁷ | ylang_any |
| b ≤ 2⌊log₂ N⌋ and 2ᵇ divides D | P⁶ ≤ 2^317 N⁵ | ylang_even_step |

All constants are uniform in E and D. In particular, the fraction of positions tends to zero uniformly for each row with the stated allowance, holding b fixed for the first row. These bounds can still exceed N for a very long time. For N = 2ʷ put a = v₂(D), R = min(a,b) and L = b−R. The underlying [count](YlangCount.lean) is

    33^(w+R) P ≤ 2^(52+L) 40^(w+R).

Using 40¹⁸ ≤ 33¹⁸·2⁵ gives [powers](YlangPower.lean) with 936 in place of 953 and 312 in place of 317 for the last two rows. This localizes [Quill](../quill/README.md) to arbitrary intervals and progressions for **prime e** in the indicated band. Quill's global count applies more broadly to composite e and to several wider bands. A single exceptional position remains possible. Neither the height goal nor Erdős 1052 is settled.

## Reconstructing a position

Keep i = 0 separate. For i positive, write J = ⌊log₂ i⌋. The [scale](YlangScale.lean) s is either ⌊log₂(E+D·2ᴶ)⌋ or one more, and s ≥ a+J. Put u = e−2j and r = u−s. At a failure, [Ginger](../ginger/GingerData.lean) and [Xenon](../xenon/XenonPrime.lean) give 3 ≤ r ≤ b, k ≡ 2 modulo 4, k < 2^(r+1), and an integer q with

    qd ≡ 1 modulo 2ᵘ,    q + ek = 3 + 2ᵘ ± 2^⌊(u+3)/2⌋.

Write ρ = min(a,r). [YlangCode](YlangCode.lean) records the sign, the one bit for s, and

- ρ+1 together with (d−1) modulo 2^(ρ+1),
- K = 2^(r−ρ) + ⌊k/2^(ρ+1)⌋,
- J together with ⌊(d−1)/2^(a+1)⌋ modulo 2ᴶ.

The highest bit of K gives r−ρ. Thus K < 2^(L+1), and the data give u and the upper part of k. For equal codes, the first sample gives equal q and hence equal ek modulo 2^(ρ+1). All exponents in the progression agree modulo 2ᵃ. As k is even and e is odd, [cancellation](YlangTransfer.lean) recovers k at the remaining precision.

Now the two values of ek agree modulo 2^(a+1). The equations give equality of d at the same precision. The second sample [extends](YlangDecode.lean) this to a+1+J bits, all available since u ≥ s+3. Returning to ek at this higher precision gives equality of the two indices modulo 2ᴶ by [cancelling](YlangStep.lean) Dk. The indices lie in [2ᴶ, 2^(J+1)), so they coincide. The two sets of samples are bounded by the cumulative Quill counts for lengths through R+1 and w, respectively.

## Verification

Lean 4.33.1, 9 modules, 25 axiom reports. The two stage replays use empty output directories with prebuilt dependencies on the portable and original paths. For a cumulative replay with the pinned Mathlib dependencies see [Camellia](../camellia/README.md) and run `bash ember-next/ylang/verify-all.sh` at archive root. Run `python3 -B check.py` here for an independent test of decoding on 769,037 synthetic equations and 179,844 parameter checks of the power bounds. Synthetic rows need not come from a unitary perfect number or a Quill path.
