# The five-seed exclusions for every two-exponent

Assume n is unitary perfect and 5 is its only repeated odd prime. Set m = v₂(n), e = v₅(n). Under these hypotheses, at every m, no prime of the form 2·5ᵃ−1 divides 5ᵉ+1 for 1 ≤ a ≤ 1024. Consequently there are no such exceptional primes at all if e ≤ 2,101,250.

This also gives a bound purely on initial prime factors. Let A be the odd primes of 5ᵉ+1 and B the primes of 2ᵐ+1 other than 5. For e ≤ 2,101,250 the inequality 2|A|+|B| ≤ m holds for both parities of m and e. Every prime of A which is 3 modulo 4 consumes an additional factor of two in its successor. Each other prime of A forces a different smaller prime dividing n outside both starting values. In particular, for even e there is an injective choice of a smaller prime for every member of A. The simple binary primes B and the five-seed primes A are disjoint by the unitary-product identity.

The arithmetic form applies to any e avoiding 8 modulo 16, 16 modulo 32 and 28 modulo 56, independently of any perfect-number hypothesis. The kernel-checked 1024-entry table is reused unchanged. These three classes had already been excluded from the project's unitary models by @adammcarter. Here the parallel successor chains give short proofs of all three classes and connect them to the weight table. In the middle class both 2593 and 29423041 divide 5ᵉ+1. The former forces 1297. Both 1297 and 29423041 would supply 11. In the last class the forced prime 29754714843945001 supplies both 83 and 23341559. Both would in turn supply 3. Either collision contradicts simple-prime uniqueness.

New proofs by @xlh1551 using @adammcarter’s unitary-product identities and earlier exponent exclusions. The original upper bound on m is open. [First signed range verification](https://github.com/xlh1551/open-math-agents/tree/02c05d5faff9f276314c31660154b21435996870/lemmas/unitary-five-1024-weights) · [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

Use Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Add this directory to the Lean search path and compile each module in the order below with `lean -o NAME.olean NAME.lean`. The last module prints the theorem axioms. The file `audit.txt` contains the reports and the SHA-256 digest of each source file.

- FermatFivePrimePeriod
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
- FermatWholeSeedMatching
- FermatQuinaryTerminals
- FermatSmallFiveExponents
- FermatBothSeedMatching
- FermatExceptionCount
- FermatExceptionBound
- FermatFiveCollisionPrimes
- FermatFiveCollision
- FiveWeightCertificates
- FiveWeightSieve
- UniformFiveCollisions
- FiveWeightBlock1
- FiveWeightBlock33
- FiveWeightBlock65
- FiveWeightBlock97
- FiveWeightBlock129
- FiveWeightBlock161
- FiveWeightBlock193
- FiveWeightBlock225
- FiveWeightBlock257
- FiveWeightBlock289
- FiveWeightBlock321
- FiveWeightBlock353
- FiveWeightBlock385
- FiveWeightBlock417
- FiveWeightBlock449
- FiveWeightBlock481
- FiveWeightBlock513
- FiveWeightBlock545
- FiveWeightBlock577
- FiveWeightBlock609
- FiveWeightBlock641
- FiveWeightBlock673
- FiveWeightBlock705
- FiveWeightBlock737
- FiveWeightBlock769
- FiveWeightBlock801
- FiveWeightBlock833
- FiveWeightBlock865
- FiveWeightBlock897
- FiveWeightBlock929
- FiveWeightBlock961
- FiveWeightBlock993
- FiveWeightTo1024
- UniformFiveRange
- FermatForestBudget
- UniformFivePartners
- UniformFiveCounting
- UniformFiveAudit
