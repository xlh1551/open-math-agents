# Kalmia | Composite exponents with a large prime factor

Suppose `FiveNoFive.Data n S` and `CamelliaFree n S d` as in [Iris](../iris/README.md). Let e = v₂(n) = pr for a prime p and an integer r > 1. Put j = bayWidth d, h = bayHeight d and u = |e−2j|.

[KalmiaRange](KalmiaRange.lean) proves that **4h + ⌊log₂ e⌋ ≤ e + 15** when p is 5 or 7 modulo 8 and 2^(u+r) ≤ 7p. In particular, u+r ≤ ⌊log₂ p⌋+2 suffices. The result applies on both sides of 2j = e. The bound for prime e is in [Jade](../jade/README.md).

## What remains for the other two classes

[KalmiaFactor](KalmiaFactor.lean) proves an exact reduction for every p in this same window. If the estimate fails, let A = 2ʲ, B = 2ᵘ, L = (u+r+2)/2. There is an integer q with

- dq = B(A−d)² + 1 and C = 1 if 2j < e, or
- dq = (A−d)² + B and C = B if 2j > e.

In the first remaining case p ≡ 1 modulo 8 and q + 2^L = 1 + B + C 2ʳ. In the second p ≡ 3 modulo 8 and q = 1 + B + C 2ʳ + 2^L. The proposed exclusions in [NEXT.md](NEXT.md) are proof plans. The general logarithmic estimate, the cost bound and the original problem remain open.

## Proof outline

1. The candidate conditions imply e ≡ 1 modulo 6 and 5 ∤ e, so r ≥ 7. Camellia gives 120e ∣ d−1 on failure. The expansion of dq on each side gives a common congruence for 2^⌊e/2⌋ 2^((u+3)/2) + q modulo each divisor of d−1.
2. Euler’s criterion at p gives the sign χ of 2^⌊p/2⌋. As r is odd, the resulting congruence is q + χ 2^L ≡ 1 + B + C 2ʳ modulo p. It holds modulo 8 as well. The size bound 16q² < B e implies q < p in the window. Both sides after moving any negative term are less than 8p, since 1 + B + C 2ʳ + 2^L ≤ (291/256) 2^(u+r). Thus the congruence gives exact equality.
3. Reduction modulo 3 gives sign (−1)^⌊p/2⌋. Opposite signs would force 3 ∣ 2^(L+1), which excludes p ≡ 5 and 7 modulo 8.

## Verification

All nine new modules and 22 theorem reports passed clean replays with the portable and original upstream objects. For a full rebuild use Lean 4.33.1, built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/kalmia/verify-all.sh` from the extracted archive root. The original upstream route additionally needs its original objects with `CAMELLIA_FULL_UPSTREAM=1`. See Camellia for the scope of the portable base.
