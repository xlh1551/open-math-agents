# Orchid | A zero-density result for prime-square exponents

Fix a prime p. The exceptional condition [OrchidBad](OrchidWitness.lean) means that **at least one** pair of witnesses `FiveNoFive.Data n S` and `CamelliaFree n S d` satisfies all three lines

    e = v₂(n) = p²,
    e ≤ 2j + s + 3,
    4h + s > e + 15.

Here j = bayWidth d, h = bayHeight d and s = ⌊log₂ e⌋. This includes every upper-side failure (2j > e) and lower-side failures with e−2j ≤ s+3. Let E(M) be the set of these primes p ≤ M, counted once each regardless of the number of witnesses. Let π(M) count all primes p ≤ M.

## Results

| Lean theorem | Statement |
|---|---|
| [orchid_density](OrchidDensity.lean) | \|E(M)\|³⁸ ≤ 2¹²³⁶ M³¹ for all natural M |
| [orchid_fraction](OrchidZero.lean) | k·\|E(M)\| ≤ M when M ≥ 2¹⁷⁷ k⁶ |
| [orchid_relative](OrchidRelative.lean) | k·\|E(M)\| ≤ π(M) when M ≥ 2²⁵¹ k⁷ |

Thus the proportion of exceptional p among all primes tends to zero. The final theorem `orchid_relative_zero` states the result with quantifiers over integers. For each positive k there is a threshold beyond which at most one prime in k belongs to E. The constants are large. In particular the relative bound for k = 2 starts at 2²⁵⁸.

The set is defined by an existence condition and is noncomputable here. The theorem gives neither an example of an exception nor an exclusion of all exceptions. It makes no assertion about the proportion among primes already known to admit Data witnesses. The remaining lower range e−2j > s+3, a pointwise height theorem and Erdős 1052 are still open.

## Proof

Take M ≥ 1, t = ⌊log₂ M⌋ and N = 2(t+1). For any exceptional witness put

    u = |e−2j|,    G = e+4−4h,    2K = u+G−4,
    a = j−h,       D = 2^j−d,      m = K+2.

[Gardenia](../gardenia/GardeniaData.lean) gives G ≤ s−12 and, on the upper side, u ≤ G+2. Hence u ≤ s+3 throughout the designated range. We have m ≤ s < N and m ≤ a. [OrchidFrame](OrchidFrame.lean) assigns the witness a tuple consisting of the side, u, K, and a block of N consecutive bits

    z = ⌊(d−1)/2^(a−m)⌋ mod 2^N.

### Why one tuple determines at most one prime

Set Y = 2^m and w = ⌊D/2^(a−m)⌋. Since 2^a ≤ D < 2·2^a and d+D = 2^j, [OrchidWord](OrchidWord.lean) gives

    (z mod Y) + w + 1 = 2Y.

The block therefore determines w. By [OrchidScale](OrchidScale.lean) the auxiliary odd q from Lantana satisfies

    w² < 4Yq < w²+8Y.

The open interval for q has length two, so it contains at most one odd integer. Consequently witnesses with the same tuple have the same q. Set C = 1 on the lower side and C = 2^u on the upper side. [OrchidCongruence](OrchidCongruence.lean) applies Nerine to show the distinct integers

    L = 2^((u+3)/2)+q,      R = 1+2^u+2C

agree modulo 30p. They are each below 30p². If another prime P > p had the same tuple then L and R would also agree modulo P. Since P > p > 30, they agree modulo 30pP. Both integers lie in [0,30pP), an impossibility. [OrchidCount](OrchidCount.lean) chooses one tuple per prime and uses this injection.

### Why there are few tuples

[OrchidStrip](OrchidStrip.lean) proves that a right shift of d−1 by any number i of bits equals a shift of y−1 by at most 12 bits for some other admissible Wattle path y. The recursive step removes 1, 5 or 9 bits directly. For longer steps it uses [wattle_strip](../wattle/WattleWords.lean), then uses oddness to absorb the one-unit discrepancy on the next bit.

Thus the number of possible blocks z is at most 13 times the size of wattleAll(N+12). Its 38th power is at most (13·60)³⁸ · 2^(15(N+12)) by [OrchidSamples](OrchidSamples.lean). Including the three other entries costs at most 2(N+3)N. Now 2^N ≤ 4M² and (N+3)⁷⁶ ≤ 2⁶⁰⁸ M. This yields the stated count.

Finally [OrchidPrimes](OrchidPrimes.lean) gives M < 2(t+1)π(M) for M ≥ 8 by bounding the central binomial coefficient at ⌊M/2⌋ from below by a power of two and from above by M^π(M). Each prime power in its factorization is at most M. The inequality (t+1)³⁸ ≤ 2²²⁸ M then yields the relative bound.

## Verification

The stage has 14 Lean modules and 26 theorem reports. [check.py](check.py) independently checks 128,780 odd rounding cases across 3,475 pairs of K and the low m bits of z. It also checks the numerical constants. The Lean proofs do not use the script.

Use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the archive root `bash ember-next/orchid/verify-all.sh` rebuilds the complete chain. Set `CAMELLIA_FULL_UPSTREAM=1` with original upstream objects for that route. See [Camellia](../camellia/README.md) for the scope of the portable base. The stage replays recorded in fresh.log and original.log rebuild Orchid with the corresponding preceding objects. [NEXT.md](NEXT.md) records the next proof design.
