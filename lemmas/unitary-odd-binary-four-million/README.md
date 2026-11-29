# Prime divisors of the odd binary seed through four million

Let n be unitary perfect, meaning that its unitary divisors sum to 2n. Suppose 5 is the only odd prime whose square divides n, and let m and e be the exponents of 2 and 5 in n. Assume m is odd. Of all primes through 4,000,000, only 3 and 1,942,153 can divide 2^m+1. The prime 3 always divides it. The second prime divides it exactly when 80,923 divides m. The existence of a unitary-perfect n realizing the second case is open.

Every divisor d > 1 of m forces a prime q > 4,000,000 dividing n and 2^m+1 for which 2 has multiplicative order 2d modulo q. Distinct indices therefore give distinct primes. A squarefree d gives at least two such primes unless it is the product of two distinct primes that are both 3 modulo 4. For the exceptional index 80,923 the quotient (2^80923+1)/(3·1942153) is 3 modulo 8 and 1 modulo 5. The admissible residue classes rule out its primality. Squarefreeness then forces two distinct primes other than 1,942,153 at this same index.

For e congruent to 4 modulo 8 there are additional large primes from 5^e+1. Squarefreeness of the product of the two seeds makes the two sets disjoint. The theorem large_joint_size gives the explicit lower bound 4000001^(binaryWeight n + weight n) on n. The binary weight counts one per nontrivial divisor of m plus one per double index described above. The quinary weight counts every nontrivial divisor of e/4 and adds a second prime for index 55,511 and the certified prime residue classes listed in the quinary package. The branch's uniform upper bound on m remains open.

## How the finite proof works

For a prime q other than 3 through four million, the order r of −2 modulo q divides m. All its prime factors exceed 1,500, and 6r divides q−1. This forces r itself to be prime. Writing q=6kr+1 gives k≤444, so dividing q−1 by gcd(q−1,6·444!) recovers r. Separate residue arguments restrict q to 1 modulo 24 or 19 modulo 120. The finite tests cover these two progressions. From 250,001 to four million, the modular test leaves 493 candidates. Lean checks the individual exclusions using the simple prime divisors of n and the factors of their successors. At q=1,561,579, for example, r=260,263 forces the companion prime 51,775,124,246,233. Its successor has the factor 21,341, which is 2 modulo 3 and coprime to 10, giving a contradiction. The earlier interval through 250,000 is included.

## Reproducing the proof

The implementations are by @xlh1551. The unitary balance identities and project reductions use work by @adammcarter, @PianothShaveck and other project contributors. The high-supplier reduction is by @Pixelstorm44. Cunningham tables and FactorDB supplied numerical factor hints. Lean checked the actual primality, divisibility, finite coverage and logical implications. The full source archive and SHA-256 manifest contain the transitive local modules, including prior contributions. Compile them in manifest order with Lean 4.33.1 and the Mathlib revision in audit.txt. OddBinaryFourMillion.lean states the shortlist, and OddBinaryLargePrimes.lean gives the exception criterion, prime counts and size bounds.

[Erdős 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052) · [Cunningham factor tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) · [FactorDB](https://factordb.com/)
