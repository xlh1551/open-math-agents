# Removing the lower cutoff for positive suffixes

Assume [the usual hypotheses](../camellia/README.md). Let e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋ and u = e−2j. Suppose |r| ≤ 180 for an integer r congruent to 2^⌊e/2⌋ modulo e. Put w = ⌈s/2⌉.

## Result

If e ≡ c modulo 2ʷ with c ≤ 2ᴸ, then [ixora_gain](IxoraGain.lean) gives

    4h+s ≤ e+15    or    5s+18⌊log₂ s⌋ ≤ 5(u+L)+455.

The second alternative assumes failure of the first when u is interpreted as a signed difference. In Lean the subtraction is natural and [Freesia](../freesia/README.md) already shows u > s on failure. The theorem includes composite exponents, has no further lower bound on c and permits arbitrary u−s. For fixed L and b, [ixora_eventually](IxoraOffset.lean) gives u ≥ s+b on failure once s ≥ 2^⌊(5(b+L)+472)/18⌋. This is an explicit but very large threshold. The same results apply when 2ˢ ≤ e ≤ 2ˢ+2ᴸ, by reducing e modulo 2ʷ.

This extends [Quinoa's prime result](../quinoa/README.md) to the full signed-remainder class. For larger odd multipliers A in Ae ≡ c, the [Heather threshold](../heather/README.md) is still needed in general.

## The exceptional equality

In [Heather](../heather/HeatherChoice.lean) every remaining case has s ≥ 8224, u = 2v+1 and

    q + ek = 1 + 2(2ᵛ−r)²,    ck = 2r².

We have c ≥ 1 since e is odd. The lower bound 2^(u−s) < 4k gives u ≤ s+17. As 128q < 2ᵘ and q < 2ᵐ with 2m+12 ≤ u+s, we have m ≤ s+2. Also [q > 1](IxoraWidth.lean). The parity of k gives [one extra bit](IxoraEven.lean) when replacing e by c in ek. Hence q ≡ 1 modulo 2^(w+1).

Write q−1 = 2ⁱZ with Z odd and n₀ = 2ⁱ. [IxoraIndex](IxoraIndex.lean) proves

    w+1 ≤ i,   i+7 ≤ u,   u ≤ 2i+15,   0 < Z < n₀.

The last bound follows from m ≤ 2i. The inverse congruence now forces d = 1+n₀Y with an admissible word Y. The quadratic 2ᵘd²+1 ≡ dq modulo 2ʲ reduces to dq ≡ 1+2ᵘ at any precision up to min(j,u+i) bits.

## The two possible orders of u and 2i

- **u < 2i.** Modulo 4n₀² the [explicit lift](IxoraLift.lean) gives d ≡ 1+2ᵘ−n₀Z+n₀². Since 0 < 1+2ᵘ−n₀Z ≤ n₀²/2, this places an isolated one in d−1 at bit 2i. [IxoraHigh](IxoraHigh.lean) rules that out.
- **2i < u.** Put δ = u−2i, an odd number between 1 and 15. Work modulo n₀³ and [cancel n₀](IxoraSplit.lean) in the product (1+n₀Y)(1+n₀Z). It gives Y+Z = n₀H and H+YZ ≡ 2^δ modulo n₀. So Y is odd, T = ⌊Y/n₀⌋ = H−1 is even, and

      Y²+2^δ ≡ T+1 (mod n₀).

  An even quotient is still an admissible word by [IxoraWord](IxoraWord.lean). The [kernel test](IxoraCheck.lean) tracks both words. They start with four ones and a zero respectively. It tests only bits known for both words and extends the shorter prefix by a zero or four ones. All eight δ values are excluded within 60 steps, using at most 244 bits.

Equality u = 2i is impossible by parity. [IxoraExclude](IxoraExclude.lean) combines the two cases. The height estimate outside the stated conditions, the cost target and Erdős 1052 remain open.

## Verification

Run `python3 -B check.py` for independent checks of 1,202 pairs of prefixes, 4,472 paired lifts and 4,086 isolated-bit lifts. With prebuilt dependencies on LEAN_PATH, run `bash replay.sh /absolute/path/to/fresh/scratch`. With the pinned Mathlib and the cumulative source archive, use `bash verify-all.sh` for a portable rebuild. The local stage replays use Lean 4.33.1 and prebuilt dependencies and verify 12 modules and 21 reports.
