# Kerria | Unbounded families satisfying the height inequality

Work under [the restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`. Let e = v₂(n), s = ⌊log₂ e⌋, j = the bit length of d and h = the least odd integer at least j−⌊log₂(2ʲ−d)⌋. The goal is **4h+s ≤ e+15**.

## Results

Let Pᵧ be the product of all primes up to y and let Qᵧ be the product of just those primes up to y that are 3 modulo 4. The empty product is 1.

1. [KerriaFamily](KerriaFamily.lean) proves the goal for **every width** whenever e = 16Qᵧk+1 with k ≤ 32768·4ʸ. It also proves the version with Pᵧ in place of Qᵧ. Both statements allow prime and composite e.
2. For y ≥ 3 put M = 16Pᵧ. If 0 < x < 64M and M divides x(x+1), then [KerriaQuadratic](KerriaQuadratic.lean) proves the goal for e = x²+x+1. Every prime divisor p of this e satisfies p > y and p ≡ 1 modulo 6.
3. [KerriaCount](KerriaCount.lean) constructs a set of **63·2^π(y) distinct exponents** with these properties between M and 2^(4y+20), both endpoints excluded. Here π(y) counts all primes through y. For instance y=31 gives 129024 exponents. [KerriaUnbounded](KerriaUnbounded.lean) proves there is such an exponent above any prescribed bound N, with all prime factors greater than N+3.

These are conditional statements about the height whenever witnesses exist at the specified exponent. The construction verifies compatibility with the prime-factor residue restriction. It does not construct unitary perfect numbers or show that any of these exponents occurs in a witness. The general inequality, cost estimate and Erdős 1052 remain open.

## The missing prime

In a failure, g = e+4−4h satisfies g+12 ≤ s. [Jasmine](../jasmine/README.md) proves g ≡ e modulo 16 and g ≥ 3. Put t = e modulo 16. Either g = t, in which case all of Jasmine's primality tests at t must hold, or g = t+16i with i ≥ 1. In the second case set b = 4i−1. Then

    e−t = 4(h+b),    g = t+4b+4.

Because b ≡ 3 modulo 4, at least one prime divisor p of b must be 3 modulo 4. [KerriaFactor](KerriaFactor.lean) proves this by descent. The logarithmic cap on g and the growth estimate 32(s+3) ≤ e give b < h. Since h is prime, p cannot divide h. Therefore **p does not divide e−t**. [KerriaGap](KerriaGap.lean) obtains g ≥ t+4p+4 and e ≥ 2^(t+4p+16).

When Qᵧ divides e−t, this forces p > y, hence e ≥ 2^(t+4y+20). But Qᵧ ≤ Pᵧ ≤ 4ʸ by [KerriaProduct](KerriaProduct.lean) and Mathlib's primorial estimate. Thus for e = 16qk+t, Qᵧ dividing q, q ≤ 4ʸ, k ≤ 32768·4ʸ and t < 16, [KerriaUniform](KerriaUniform.lean) forces any failure to have g=t. Choosing t=1 excludes that possibility.

## Why the counted family works

For e = x²+x+1 with M dividing x(x+1), all primes through y divide e−1 and e ≡ 1 modulo 16. The size condition gives e < (x+1)² ≤ (64M)² ≤ 2^(4y+20), so the same missing prime argument applies. For p dividing e, x³ ≡ 1 modulo p. If x ≡ 1 then p divides 3, impossible since p > y ≥ 3. The multiplicative order is three, so 3 divides p−1 and p ≡ 1 modulo 6.

[KerriaCRT](KerriaCRT.lean) splits Pᵧ into coprime complementary products A,B, assigning the extra factor 16 to the side containing 2. Choose x₀ in [0,M) so that the factors on the first side divide x₀ and those on the other side divide x₀+1. [KerriaCodes](KerriaCodes.lean) recovers the chosen subset of primes from divisibility of x₀. For each subset take x = x₀+jM for j from 1 to 63. The residue and quotient of x recover the subset and j, and x²+x+1 is strictly increasing. This proves the cardinality claim.

## Verification

Run `python3 -B check.py` in this directory. The independent script tests 80000 examples of the missing prime calculation and independently constructs the sets for ten values of y. It exhausts all residues modulo M and checks all prime divisors of the constructed e for y = 3, 5, 7. For larger y it checks congruences, sizes and distinctness. The sum of the ten set sizes is 257796, with no claim of disjointness across different y.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` including `Mathlib.NumberTheory.Primorial`. For this stage alone, run `bash replay.sh /absolute/empty/directory` with Jasmine and all predecessors on LEAN_PATH. For the full portable rebuild run `bash verify-all.sh` with matching Mathlib. The two stage replays use separate empty output directories with prebuilt portable and original dependencies. The supplement contains only Kerria.

The workspace's partial Mathlib build lacked seven modules. The [source hashes](mathlib-inputs.txt) identify the files rebuilt from the pinned checkout in scratch. With a matching partial cache, `bash prepare-partial-mathlib.sh /absolute/mathlib /absolute/new-directory` builds an overlay for those modules. Prepend it to LEAN_PATH. A complete Mathlib build already contains them.
