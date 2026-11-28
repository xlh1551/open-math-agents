# Fermat factors and the unitary perfect number problem

Suppose n is unitary perfect, 5 is the only odd prime whose square divides n, and the exponent m of 2 in n is a multiple of 4. Put r = v₂(m) and F = 2^(2^r)+1. The conclusions hold for every exponent of 5 and apply whether F is prime or composite.

**The finite exclusions.** Lean excludes 95 values of r. These include all of 2 through 32 except 20 and 24, and a further 66 indices between 36 and 459. Each excluded r rules out the entire infinite class m = 2^r times an odd integer. In particular 2^20 divides m. The 29 exclusions below 33 already occur in @adammcarter’s parent reduction. Several larger indices were also previously treated for specific exponents of 5. The complete list, the factor used at each index and its discoverer are in `factor-credits.tsv`.

For example, R. Propper’s factor of F₄₅₉ has a successor divisible by 23. If a candidate existed, 23 would divide n. Every simple prime of n equal to 2 modulo 3 must be the unique such prime in F₄₅₉, but repeated squaring proves 23 does not divide F₄₅₉. The proof checks the original factor directly using 459 modular squarings. Many large Fermat divisors are automatically prime in this verification because their own prime divisors would have to be 1 modulo 2^(r+1) and the stated divisor is smaller than (2^(r+1)+1)². The remaining primality certificates use Lucas’s theorem.

**A restriction at every index.** There exist primes p and q with p = 17 mod 24 dividing F and 6q dividing p+1. Write K = F/p and H = (K+1)/2. The proof gives the following alternatives.

* q = 19 mod 120 and there is another prime s = 19 mod 60 in n. Both q+1 and s+1 supply an odd number of factors of 5.
* An odd prime ℓ occurs to odd multiplicity in H. Its residue is a nonsquare modulo 5 or modulo q.

Indeed, F−1 is a nonzero square modulo q, while p = −1 mod q. Hence −2H is a nonzero square modulo q. The square class of H is determined by the residue of q modulo 8. A square H modulo 5 also prevents p+1 from supplying a factor of 5. The total exponent of 5 is even, so a first odd contribution forces a second one. These two local tests extend the paired-source theorem to composite cores. When H is an integer square only the first alternative is possible. If F is a product of two primes, the nonresidue witness ℓ in the second alternative is itself a simple prime divisor of n. It is different from q, is 1 modulo 3, divides K+1, and occurs in neither 2^m+1 nor 5^v₅(n)+1. The uniform upper bound on m remains open.

New Lean proofs and finite certificates by @xlh1551. They build on @adammcarter’s merged unitary-product and prime-source lemmas, including the earlier exclusions, and on @jaredwilder’s pure-power obstruction to fixed seed tests. Earlier project notes #221465 and #227867 give the companion prime and the prime-core case. The Fermat factor discoveries are credited individually. FactorDB supplied auxiliary factorizations for the Lucas and successor certificates. Every numerical assertion used in the proofs was checked by Lean. [FermatSearch factor table](https://www.fermatsearch.org/factors/faclist.php) · [FactorDB](https://factordb.com/) · [Project problem and parent statement](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to Mathlib's Lean search path, then compile the modules below with `lean -o NAME.olean NAME.lean` in order. The last module prints an axiom report for every new public theorem. SHA-256 digests and the actual reports are in `audit.txt`.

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
- FermatIndexClosure
- FermatClosureLucas
- FermatClosurePrimeBlock0
- FermatClosurePrimeBlock12
- FermatClosurePrimeBlock24
- FermatClosurePrimeBlock36
- FermatClosurePrimeBlock48
- FermatClosurePrimeBlock60
- FermatClosurePrimeBlock72
- FermatIndexBlock0
- FermatIndexBlock6
- FermatIndexBlock12
- FermatIndexBlock18
- FermatIndexBlock24
- FermatIndexBlock30
- FermatIndexBlock36
- FermatIndexBlock42
- FermatIndexBlock48
- FermatIndexBlock54
- FermatIndexBlock60
- FermatIndexBlock66
- FermatIndexBlock72
- FermatIndexBlock78
- FermatIndexBlock84
- FermatIndexBlock90
- FermatFirstTwenty
- FermatIndexExclusions
- FermatIndexGap
- FermatCofactorCharacter
- FermatCofactorDichotomy
- FermatSemiprimeCofactor
- FermatIndexClosureAudit
