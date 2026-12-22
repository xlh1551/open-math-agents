# Anise | Small gaps have density zero relative to all primes

## Result

Assume the [restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`. In particular, d > 1 divides 2ᵉ+1, 3 does not divide d, and the ordinary forest of d has zero odd cost. Write

    e = v₂(n),    j = ⌊log₂ d⌋+1,    g = e+4−4h,

where h is the least odd integer at least j−⌊log₂(2ʲ−d)⌋. The gap g is odd and at least 3. Small values of g put h close to its upper bound.

Let Z be any function from natural numbers to natural numbers with Z(e) = o(log e). For every positive integer k, once N is sufficiently large there is a single set E ⊆ {1,…,N} such that

    k |E| ≤ π(N),
    4h + Z(e) < e+4   for every witness with e ≤ N and e outside E.

This is [anise_varying](AniseThreshold.lean). The threshold can vary arbitrarily with e subject to the growth condition. For example, one may take the integer square root of ⌊log₂ e⌋. The Lean hypothesis says that for every natural c, eventually c Z(e) ≤ ⌊log₂ e⌋. Taking the running maximum of Z preserves this property, since any fixed finite initial segment is eventually dominated by ⌊log₂ N⌋.

The denominator π(N) counts **all primes through N**. The set E covers all exceptional exponents, even composite ones, and works simultaneously for all choices of n, S and d. Thus the fraction of all primes through N with a small-gap witness tends to zero. The proportion among primes that have any witness remains unknown.

## Finite bounds

Let N ≥ 1 and t = ⌊log₂ N⌋. For a common integer cutoff Z ≥ 1 satisfying 2Z ≤ t, let E_F(N,Z) be [zephyrSmall N Z](../zephyr/ZephyrCover.lean). It counts distinct odd exponents through N with a [forest witness](../zephyr/ZephyrWitness.lean) of gap at most Z. The least label must have prime cost. For composite exponents the forest must additionally be Woodruff-admissible at the least prime factor. This set includes every original witness in range by [zephyr_inclusion](../zephyr/ZephyrCover.lean).

Lean proves both bounds

    t² |E_F(N,Z)| ≤ 614500 N Z,
    t  |E_F(N,Z)| ≤ 1843500 Z π(N).

The first is [anise_density](AniseCount.lean). The second is [anise_log](AnisePrimes.lean), using the prime count `Nat.count Nat.Prime (N+1)`. For Z = 0 the set is empty. [AniseZero](AniseZero.lean) gives the quantified density statement for the whole forest class and its subset of prime exponents. [AniseOriginal](AniseOriginal.lean) transfers the conclusion to the original data with a common cutoff Z(N).

The new bounds supersede the paper estimates in [Yucca](../yucca/DENSITY.md) and [Zephyr](../zephyr/NEXT.md). The large constant matters. The second estimate by itself beats the trivial prime fraction bound of one only for t > 1843500 Z. It gives no vanishing fraction at Z comparable with t. The general target 4h+⌊log₂ e⌋ ≤ e+15, the cost bound and Erdős 1052 remain open.

## How the estimate follows

1. **The sieve mass.** Fix an odd gap g ≥ 3 and R = 6|g−4|. Put σ(R) = ∑_{m∣R} 1/m. For X = 2ʳ let A sum 1/a over squarefree a ≤ X coprime to R. Let H be [Zephyr's mass](../zephyr/README.md) at D = X², which sums 2^ω(d)/d over squarefree d ≤ D coprime to R. Here ω counts distinct prime divisors.

   [Dyadic blocks](AniseDyadic.lean) give ∑_{1≤n≤X} 1/n ≥ r/2. Each n has a [decomposition](AniseDecompose.lean) n = s²ma with m dividing R and a contributing to A. To see this, strip a square to leave a squarefree integer and split off its greatest common divisor with R. The [covering inequality](AniseBasics.lean) and ∑ 1/s² ≤ 2 give [r/2 ≤ 2σ(R)A](AniseFirst.lean).

   For an ordered pair a,b in A put k = gcd(a,b), x = a/k and d = (a/k)(b/k). Then d contributes to H. The [triple](AnisePair.lean) k,d,x recovers the pair as kx,k(d/x), with [weight](AniseProduct.lean) 1/(k²d). For each d there are at most [2^ω(d) divisors](AniseDivisors.lean) x. Summing yields [A² ≤ 2H](AniseSecond.lean). Hence [r² ≤ 32σ(R)²H](AniseBound.lean). With the Zephyr cutoffs, this bounds r² times the number of distinct exponents in (M,N] at gap g by 64 N σ(R)².

2. **Averaging over gaps.** For fixed m, [sort](AniseOrder.lean) the two divisors in σ(m)² as a ≤ b, allowing both orders. Drop a∣m and [count multiples](AniseMultiples.lean) of b through Y by Y/b. After exchanging sums, [telescope](AniseSquare.lean) using 1/b² ≤ 2/b−2/(b+1). This gives

       ∑_{m=1}^Y σ(m)² ≤ 2Y ∑_{a=1}^Y (1/a) ∑_{b=a}^Y 1/b²
                         ≤ 4Y ∑_{a=1}^Y 1/a² ≤ 8Y.

   [AniseAverage](AniseAverage.lean) verifies the estimate. A given R can come from at most two gaps, 3 and R/6+4. Taking Y = 6Z bounds [the sum over gaps](AniseGaps.lean) by 96Z.

3. **Cutoff and total count.** For t ≥ 288 put r = ⌊t/9⌋, D = 2^(2r), M = 128D⁴t. [AniseCutoff](AniseCutoff.lean) uses [Umber](../umber/UmberGrowth.lean) to prove r²M ≤ N, since r ≥ 32 and 9r ≤ t. The sieve hypotheses hold simultaneously for all relevant gaps. [Charge the initial interval once](AniseCount.lean) to obtain r²|E_F| ≤ N+64·96NZ ≤ 6145NZ. Now t ≤ 10r. For t < 288, the bound |E_F| ≤ N suffices.

4. **Comparison with primes.** Every prime power in the factorization of a binomial coefficient C(N,i) is ≤ N by Mathlib's `Nat.pow_factorization_choose_le`. Hence [C(N,i) ≤ N^π(N)](AniseChoose.lean). Sum over i to find

       2^N ≤ (N+1)N^π(N) ≤ 2^((t+1)(π(N)+1)).

   For t ≥ 2 we have π(N) ≥ 1, so [N ≤ 3tπ(N)](AnisePrimes.lean). This proof needs only finite sums and integer powers.

## Verification

The 21 modules have 51 theorem reports. [audit.py](audit.py) verifies their names and allows only propext, Classical.choice and Quot.sound. The portable and original replays use separate directories and prebuilt dependencies. Each checked the first ten modules, then verified their hashes before continuing with the last eleven.

[check.py](check.py) independently tests 112 harmonic estimates, 39,463 ordered pair reconstructions, 2,048 divisor and gap averages, 3,809 cutoff choices and 1,024 central binomial and prime comparisons. The Lean proofs use none of these tests as premises.

For a complete replay use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/anise/verify-all.sh` from the extracted complete archive root. The optional original route needs `CAMELLIA_FULL_UPSTREAM=1` and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.

[Next pointwise target](NEXT.md) records a separate exploratory plan.
