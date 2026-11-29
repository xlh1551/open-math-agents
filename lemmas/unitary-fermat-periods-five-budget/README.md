# Prime factors of Mersenne numbers and the exponent of five

Let n be a unitary perfect number whose only repeated odd prime factor is 5. Write m for the exponent of 2 in n, assume 4 divides m, and put r = v₂(m), D = 2ʳ − 1, F = 2^(2ʳ) + 1 and e = v₅(n).

**Counting factors of five.** If F is prime, then e ≥ 2^ω(D), where ω counts distinct primes. Every nontrivial squarefree divisor d of D forces a prime q dividing n with q ≡ 19 modulo 120, v₅(q+1) odd and the multiplicative order of 2 modulo q exactly 2d. Distinct divisors force different primes because the order determines d. The unitary-product identity adds their separate contributions to e. There are 2^ω(D) − 1 such divisors, and e is even.

The cyclotomic factor Φ₂d(2) is 3 modulo 8 for every odd squarefree d. Starting from Φ₂(2) = 3, adjoining a new odd prime p to d gives Φ₂dp(2)Φ₂d(2) = Φ₂d(2ᵖ) ≡ Φ₂d(0) = 1 modulo 8. The restrictions on prime factors of the squarefree successor of F force every prime of this factor outside the class 1 modulo 8 to supply an odd number of fives.

A bound directly in terms of the index is e ≥ 2^Ω(r), where Ω counts prime factors with multiplicity. Each prime power pᵏ dividing r, k ≥ 1, occurs as the exact order of 2 modulo a prime divisor of D. Indeed Φ_{pᵏ}(2) has a prime factor, and p itself cannot divide that value. Distinct orders again give different primes. This counting assertion about Mersenne numbers holds for all positive r.

**Distinct primes in the successor of F.** Every divisor d of D supplies a prime in 2ᴰ+1 with exact order 2d. For each nontrivial squarefree d, the proof supplies a second distinct prime of that same order, with one possible exception. An exception requires d to be the product of exactly two primes, both 3 modulo 4. The proof evaluates the cyclotomic polynomial Φ₂d at 2 and 3 modulo 5. Its value at 2 can equal 4 only in that exceptional case, whereas a prime block would have to be 19 modulo 120. The full count is the number of divisors of D plus the number of nontrivial squarefree divisors outside the exception. This extends the earlier double count for prime d.

**Which indices obstruct a prime Fermat core?** Call an index r obstructed when 2ʳ − 1 has a prime factor p ≡ 5 modulo 6. Under the unitary perfect hypotheses above, an obstructed r forces F to be composite. The occurrence of the obstruction alone is an unconditional statement about 2ʳ − 1. The compositeness conclusion uses the unitary perfect hypotheses.

Dirichlet’s theorem on primes in arithmetic progressions gives arbitrarily large obstructed indices avoiding every divisor from 2 through any chosen cutoff. Passing to a divisor-minimal obstruction gives d with arbitrarily large least prime factor. Every witness at d has exact order d. In particular no finite set of divisors detects precisely this obstruction. In every arithmetic progression of indices there is an entire subprogression with a common witness prime. Its exact order can avoid all small divisors. A uniform upper bound on the exponent m remains open.

Proofs by @xlh1551, drawing on @adammcarter’s unitary-product and prime-source lemmas, @jaredwilder’s observations about orders and fixed seed tests, and Mathlib’s proof of Dirichlet’s theorem. Earlier project notes #221465, #227867 and #232369 describe the companion prime, the earlier counting bound and the composite cofactor alternatives. @GlobalARB’s note #231627 studies exclusions in the exponent m. The progression results here concern r = v₂(m). [Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2)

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
- FermatBlockSplitting
- EvenFiveRoughIndices
- EvenFiveDirichletIndices
- FermatMinimalPeriods
- FermatPrimitiveObstructions
- FermatPeriodsFiveBudgetAudit
