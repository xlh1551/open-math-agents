# A square bound for the first failing denominator

Suppose Q > 1 is odd, ℓ > 0, Λ = 2^ℓ−1 and Q divides Λ. Let P, α, γ all be coprime to Q. Let b be the [Ulmus sequence](../ulmus/UlmusSeries.lean) with parameters α, βQ, γ. Take the least n such that Q^(n+1) does not divide ΛP bₙ.

[SennaSquare](SennaSquare.lean) proves

    Q^(n+1) ∣ Λ².

Thus the reduced Horner denominator D from [Osmanthus](../osmanthus/README.md) divides Λ². In particular T = D/gcd(D,Λ) divides Λ. This is stronger information about the prime factors than the general repair bound T ∣ Q²(n+2) from Nolana. The extra hypothesis on α matters here.

## The last two nonzero terms

Fix an odd prime p dividing Q. For every m ≥ 1, [at least one coefficient](SennaInterval.lean) with index in [m,2m−1] is nonzero modulo p. For m = 1 use b₁ = −α. Otherwise suppose they all vanish. The [earlier interval lemma](../ulmus/UlmusInterval.lean) applied at m−1 forces bₘ₋₁ to be nonzero modulo p. Write t = m−1 and choose the last index j < t with bⱼ nonzero modulo p. This exists because b₀ = 1.

The recurrence for bₜ₊ⱼ₊₂ forces the square coefficient at t+j to vanish modulo p. But in this sum [only two terms survive](SennaCross.lean), at j and t. Their sum 2bⱼbₜ is nonzero modulo p, a contradiction.

## Using the first failure

For n ≥ 2 apply the lemma at m = ⌊n/2⌋. It gives [an index i < n](SennaHalf.lean) with n+1 ≤ 2(i+1) and p ∤ P bᵢ. For n = 1 take i = 0. Minimality gives Q^(i+1) ∣ ΛP bᵢ. Squaring and comparing prime exponents at p gives the claim. We can use a different i at each p.

[SennaShape](SennaShape.lean) checks the coprimality hypotheses in the fully reduced ratio case and [SennaExpansion](SennaExpansion.lean) carries the improved bound through the Horner congruence. It follows that (n+1)⌊log₂ Q⌋ ≤ 2ℓ, used in [SennaScale](SennaScale.lean). The application to a stronger width estimate still needs a bound on the number of shifts.

## Verification

Run `python3 -B check.py` for 91,440 nonvanishing intervals and 8,130 denominator checks, including 36 first failures with n ≥ 4. The local Lean replays check 7 modules and 10 theorem reports with prebuilt dependencies. Use `bash replay.sh /absolute/path/to/fresh/scratch` or the cumulative `bash verify-all.sh` for a separate rebuild.
