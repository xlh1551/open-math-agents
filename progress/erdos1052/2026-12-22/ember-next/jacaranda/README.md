# A second sign for the window bound

Under [the usual hypotheses](../camellia/README.md), set e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋ and u = e−2j. A failure means 4h+s > e+15. Put w = ⌈s/2⌉.

## New prime restriction

For prime e, odd positive A and Ae ≡ c modulo 2ʷ with c ≤ 2ᴸ, assume

    18⌊log₂ s⌋ > 447 + 5⌊log₂ A⌋.

Then a failure requires both

    16A ≤ 17c · 2^(u−s),      2j+s+⌊log₂ A⌋ ≤ e+L.

See [JacarandaPrime](JacarandaPrime.lean) and [JacarandaHeight](JacarandaHeight.lean). This applies even for large A/c. The logarithmic hypothesis makes the threshold large even when A is modest.

In the [Ginger record](../ginger/GingerData.lean), qd ≡ 1 and q+ek ≡ 3 modulo 2ʷ. If ck < A, [transfer](JacarandaTransfer.lean) gives Qd ≡ A for Q = 3A−ck, hence 2A < Q ≤ 3A. Q is odd. The argument below rules this out. Thus A ≤ ck, and the [Xenon](../xenon/README.md) bound on k proves the result.

## Why the windows differ

Let Q < 2ᵐ. For each 1 ≤ i ≤ w−m write a = 1+((d−1) mod 2ⁱ). The [state](JacarandaState.lean) z given by Qa = A+2ⁱz lies in [1,Q]. Its residue modulo 2ᵐ is determined by the m bits of d−1 starting at i. Two equal windows at distance r force the same z and hence QF+A = 2ʳA for a natural F.

[JacarandaPeriod](JacarandaPeriod.lean) proves r ≥ 2 and 2^(r−2) ≤ F < 2^(r−1). Since Q−A is even and Q odd, d ≡ 2ʳ−F modulo 2^(r+1). Subtracting one puts a solitary one at bit r−1, contrary to the allowed words. No coprimality between Q and A is needed. The [injection](JacarandaWindows.lean) into the Quill samples gives

    33ᵐ w ≤ 33ᵐ m + 2²³ 40ᵐ.

For s ≤ 2w use 33ᵐ m ≤ 8·40ᵐ. The [integer power estimates](JacarandaLog.lean) (2²⁴+16)¹⁸ < 2⁴³³ and 40¹⁸ ≤ 2⁵ 33¹⁸ give 18⌊log₂ s⌋ ≤ 432+5m. Taking m = ⌊log₂ A⌋+3 gives 447 above. Two extra bits can be insufficient, as A = 7 and Q = 17 illustrate.

## Sharper bounds in the earlier cases

The same count for the opposite sign lowers the previous 455 to **437**. Each of the following implies 5s+18⌊log₂ s⌋ ≤ 5(u+L)+437 on failure.

- [Prime rational](JacarandaNegative.lean). For prime e and odd positive A, assume Ae ≡ c modulo 2ʷ, 5A ≤ 6c and c ≤ 2ᴸ.
- [Exact fractional](JacarandaFraction.lean). For prime e assume Ae = 2ᵃ+c with odd A ≤ 127, 0 < c < A and c ≤ 2ᴸ.
- [Signed](JacarandaSigned.lean). For any e with |r| ≤ 180 and 2^⌊e/2⌋ ≡ r modulo e, assume Ae ≡ c modulo 2ʷ, A positive odd, c ≤ 2ᴸ and 4(3+2r²)A ≤ 2^(u−s)c.
- [Unit multiplier](JacarandaUnit.lean). For the same r and e, assume just e mod 2ʷ ≤ 2ᴸ. In particular u ≥ s+b when s ≥ 2^⌊(5(b+L)+454)/18⌋.

The unrestricted height estimate, the general cost bound and Erdős 1052 remain open.

## Verification

Use `python3 -B check.py` to reproduce the independent checks of 1,532 examples, including 187 with a shared factor, and 1,025 extremal counts. Run `bash replay.sh /absolute/path/to/fresh/scratch` on prebuilt dependencies, or `bash verify-all.sh` on the cumulative sources and pinned Mathlib. The two local stage replays check 11 modules and 27 axiom reports with Lean 4.33.1.
