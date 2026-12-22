# Berberis | A failure rarely exceeds the target by a small amount

Use the [Camellia hypotheses](../camellia/README.md). Write e = v₂(n), h = bayHeight d and s = ⌊log₂ e⌋. The target is 4h+s ≤ e+15. For a failure, the gap g = e+4−4h is odd with 3 ≤ g ≤ s−12. The excess above target is s−11−g. Write π(N) for the number of primes up to N.

## Direct result

Let w(s) ≥ 0 be any integer allowance with w(s) = o(s), such as a constant or ⌊√s⌋. The number of **distinct exponents e ≤ N** with at least one restricted witness satisfying

    0 < 4h+s−e−15 ≤ w(s)

is o(π(N)). [berberis_overshoot](BerberisOvershoot.lean) gives the following integer formulation. For each positive k, for all sufficiently large N there is a single set V ⊆ [1,N] with k|V| ≤ π(N). Outside V, every restricted witness up to N either satisfies the height estimate or violates it by more than w(s).

This counts composite and prime exponents together. In particular it bounds the exceptional fraction among all primes. It does not give a fraction among represented witnesses. There may be larger violations and individual small violations. The height inequality, cost bound and Erdős 1052 remain open.

## Arbitrarily placed gaps

For each s let G(s) be a finite set of permitted gap values. Its elements can vary freely with s. If |G(s)| = o(s), [berberis_moving_zero](BerberisResult.lean) proves that the number of distinct e ≤ N admitting a failure with g in G(⌊log₂ e⌋) is o(π(N)). For the direct result take the image of 0 ≤ i < w(s) under truncated subtraction s−12−i. Any zero introduced by truncation cannot be an actual gap.

Alternatively choose one finite set G at the outer cutoff N. Put t = ⌊log₂ N⌋. For t ≥ 252 let P count the distinct exceptional exponents e in [1,N] with gap in G. [BerberisRelative](BerberisRelative.lean) gives

    t³ P² ≤ 2²⁶ N² |G|,     t P² ≤ 2³⁰ |G| π(N)².

Thus G may also vary with N with |G| = o(log N), including a thin band near the largest allowed gap. The first bound holds in [E,E+N) for any E when every selected gap is at most t, by [berberis_slice](BerberisBound.lean). Beyond the initial interval this gap restriction matters.

## Proof

1. Set σ(m) = ∑_{b∣m} 1/b and H_b = ∑_{1≤a≤b} 1/a. [Inserting the largest term](BerberisOrder.lean) gives σ(m)⁴ ≤ 4∑_{b∣m} H_b³/b. For T_k = ∑_{1≤b≤Y} H_bᵏ/b² the same inequality and a sum exchange give [T₀ ≤ 2 and Tₖ ≤ 2k Tₖ₋₁](BerberisSeries.lean). Hence T₃ ≤ 96. Summing the divisor estimate over m ≤ Y gives [∑ σ(m)⁴ ≤ 384Y](BerberisMoment.lean).
2. Every value of 6|g−4| comes from at most two eligible gaps. For odd g ≥ 3 in G with g ≤ t, [Cauchy–Schwarz](BerberisGaps.lean) gives (∑ σ(6|g−4|)²)² ≤ 4608 t |G|. Apply [Aster](../aster/README.md) and use N ≤ 3tπ(N) from [Anise](../anise/AnisePrimes.lean).
3. For moving sets, fix k and choose t large enough that for all s ≥ ⌊t/2⌋ we have (48k)²·2²⁶|G(s)| ≤ s. The cumulative bound at cutoff 2^(s+1) gives [48k(s+1)Pₛ ≤ 2^(s+1)](BerberisScale.lean) for every upper block. Sum from ⌊t/2⌋ through t by [geometric summation](BerberisMoving.lean) and include at most 2^⌊t/2⌋ lower positions. This gives 3kt times the count at most 2ᵗ ≤ N ≤ 3tπ(N).

## Verification

Lean 4.33.1, 11 modules, 26 axiom reports. The two stage replays use empty output directories and prebuilt portable and original dependencies. For a cumulative replay see [Camellia](../camellia/README.md) and run `bash ember-next/berberis/verify-all.sh` from the archive root. Run `python3 -B check.py` for independent exact checks of 3,072 prefix moments, the largest weighted sums for each set size at 512 cutoffs, 384 harmonic recurrences, 3,593 dyadic cutoffs and 501 scales for the excess above target.
