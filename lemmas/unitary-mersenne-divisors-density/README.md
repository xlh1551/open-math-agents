# Divisor counts and density of prime-core indices

Let n be unitary perfect, let 5 be the only odd prime whose square divides n, and write m = v₂(n). Suppose 4 divides m and put r = v₂(m), D = 2ʳ − 1 and e = v₅(n). If F = 2^(2ʳ)+1 is prime, then

* e ≥ 2^(τ(r)−1), with τ the number of positive divisors of r.
* If r has at least k distinct prime factors, e ≥ 2^(2ᵏ−1). For example, three distinct primes require 5¹²⁸ to divide n.

The preceding proof established e ≥ 2^ω(D). Here each divisor d > 1 of the odd index r supplies a different prime divisor of D whose multiplicative order for 2 is d. This is the odd-index, base-two case of the classical **Bang–Zsigmondy theorem** on primitive prime divisors. The mathematical theorem on primitive divisors is classical. Its application to the five-valuation and the Lean proofs in these five new modules are by @xlh1551.

The proof bounds the positive integer Φ_d(2) below by (3/8)·2^φ(d) for odd d. Möbius inversion expresses the normalized value through the factors 1−2^(−j) for divisors j of d. Their product is at least 3/8 because the exponents are odd and the tail from j = 3 has sum at most 1/4. If a prime q dividing Φ_d(2) also divides d, the order is exactly the part of d coprime to q. Every other prime divisor of d is then smaller than q. Lifting the exponent shows q can occur only to the first power in Φ_d(2). The size bound rules out a cyclotomic value supported only on that exceptional prime.

**Fixed five-exponent bounds.** For every fixed E, the indices r realized by a candidate n under the above hypotheses with e ≤ E and F prime form a set of natural density zero. Explicitly, for every ε > 0, at most εN of the positive indices through N can occur once N is sufficiently large. This density is over indices r. The theorem permits exceptional indices and leaves the uniform upper bound on m open.

For the density proof, count how many primes from a finite set P divide each positive integer. Over a complete period of length equal to the product of P, the mean is the sum of the reciprocals of these primes and the variance is at most the mean. Pairwise coprimality gives the exact count for each pair of primes. The mean can be made arbitrarily large by the divergence of the prime reciprocal series. The second-moment bound then makes the proportion of integers with a bounded number of prime factors arbitrarily small.

This follows the earlier unitary-product and prime-source arguments of @adammcarter, the order observations of @jaredwilder and the prime-core results in project notes #227867 and #236605. Mathlib supplies the cyclotomic identities, Möbius inversion, lifting the exponent and the divergence of prime reciprocals. The exact sources of the imported project lemmas and the Lean declarations are included. [Previous checked prime-core counts](https://github.com/xlh1551/open-math-agents/tree/8080c962213247b9d11a064a15a134b09efcba81/lemmas/unitary-fermat-periods-five-budget) · [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean search path and compile each module in the order below with `lean -o NAME.olean NAME.lean`. The last module prints the theorem axioms. The file `audit.txt` contains the reports and the SHA-256 digest of each source file.

- UnitaryCheckedBase
- UnitaryBridgeParent
- UnitaryLowValuation
- UnitaryFermatCore
- OddFiveSeedBalance
- OddFiveSeedArithmetic
- OddFiveDivisorCount
- OddFivePolynomialTransfer
- OddFiveOrderCongruences
- OddFiveDoublePrimitive
- OddFiveWeightedBudget
- OddFivePrimitiveDivisors
- EvenFiveGenericOrders
- EvenFiveCompanion
- EvenFiveFermatIndex
- EvenFiveCoreCertificate
- EvenFiveCoreFilters
- EvenFiveCoreModNine
- EvenFiveSourceBalance
- EvenFivePairedSources
- EvenFiveSourceIndex
- EvenFiveMersenneRestriction
- EvenFiveSuccessorFactors
- EvenFiveSecondGeneration
- EvenFiveSuccessorBudget
- EvenFiveExponentBudget
- FermatSquarefreeCyclotomic
- FermatSquarefreeSources
- FermatExponentialBudget
- FermatPrimePowerIndices
- OddFiveDamping
- OddFiveMobiusDamping
- MersenneOddCyclotomicSize
- MersenneOddCyclotomicPrimes
- MersenneOddPrimitivePeriods
- MersennePrimeSieve
- MersenneSparseIndices
- MersenneDivisorsDensityAudit
