# Rational approximations to prime exponents

Under [the standing hypotheses](../camellia/README.md), suppose 4h+s > e+15 with prime e, where s = ⌊log₂ e⌋, h = bayHeight d and j = bayWidth d. Write u = e−2j, w = ⌈s/2⌉.

## Result

For every odd positive A and every c ≤ 2ᴸ, the following two tests each imply

    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 455.

1. [GorsePrime](GorsePrime.lean) requires Ae ≡ c modulo 2ʷ and 5A ≤ 6c. Both A and c can vary. A = 1 includes the positive residues of [Quinoa](../quinoa/README.md). For fixed L and any prescribed b, [GorseOffset](GorseOffset.lean) gives an explicit threshold in s beyond which u ≥ s+b.
2. [GorseFraction](GorseFraction.lean) handles exact equalities Ae = 2ᵃ+c with 0 < c < A and A ≤ 127. For a Wagstaff prime, 3e = 2ᵃ+1, take L = 0.

The numerical constant matters. With L = 0, the lower bound on u−s only becomes positive at ⌊log₂ s⌋ = 26. The theorem describes a growing restriction for large exponents. It supplies no existence statement for these prime families.

[Periodic binary suffixes](GorseSuffix.lean) give another application. If the lowest w bits of e agree with x+2ᵇy(1+2ᵖ+⋯+2^((v−1)p)) and b+pv ≥ w, use A = 2ᵖ−1 and c = Ax−2ᵇy, subject to 5A ≤ 6c and c ≤ 2ᴸ. This follows by summing the geometric series. The formula also works if there is a carry.

## Proof

The key estimate [gorse_bound](GorseWindows.lean) is valid for odd A, 2A ≤ Q < 2ᵐ and 2ʷ ∣ Qd+A, assuming the usual digit and path conditions on d. It gives

    33ᵐ w ≤ 33ᵐ m + 2²³ 40ᵐ.

Here A and Q may share a factor. At a shift i from 1 through w−m, write a = 1+((d−1) mod 2ⁱ). As d is odd, a < 2ⁱ. The [integer state](GorseState.lean) z = (Qa+A)/2ⁱ belongs to [1,Q]. The next m bits of d−1 determine z modulo 2ᵐ, hence exactly. A repeated window at distance r would therefore give QF+A = 2ʳA with 0 < F ≤ 2^(r−1). But 4 ∣ Q+A forces d ≡ F+2ʳ modulo 2^(r+2). The resulting [isolated bit](GorsePeriod.lean) is impossible. Counting these distinct windows gives the estimate.

On a prime failure, [the signed equation](../xenon/XenonFifteen.lean) has the form q+ek = 3+2ᵘ ± 2^((u+3)/2), with k ≥ 6. We also have qd ≡ 1 modulo 2ʷ. The [transfer lemma](GorseTransfer.lean) gives the required congruence with Q = kc−3A. Thus it suffices to prove kc ≥ 5A. The first test gives this immediately.

For the second test suppose kc < 5A. The [error estimate](GorseError.lean) gives |A·2ᵘ−k·2ᵃ| < 2^(u−1). As k < 5A we need u ≤ a+2, so both terms are multiples of 2^(u−1). Hence they are equal. Odd A and k ≡ 2 modulo 4 then give [k = 2A](GorseExact.lean). Thus c ≤ 2, and parity forces c = 1. This implies ek = 2ᵘ+2. [GorseException](GorseException.lean) excludes it by comparing q to 2^((u+3)/2) in the possible height gaps.

## Verification

Run `python3 -B check.py` for independent checks of periods, windows, repeated suffixes and fractional alignments. To replay these 11 modules with prebuilt dependencies on LEAN_PATH, use Lean 4.33.1 and `bash replay.sh /absolute/path/to/fresh/scratch`. For a portable rebuild use `bash verify-all.sh` with the pinned Mathlib and the cumulative archive. Both local stage replays check 29 theorem reports.
