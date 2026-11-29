# Large primes congruent to 7 modulo 8 in every large completion

For every cutoff L there is an exponent threshold A such that a completion with binary exponent a>A must contain a prime r>L with r≡7 mod 8. This holds for all natural exponents a in the exponent-764 divisibility problem introduced by @Dolcruz (#47219).

The conclusion can be located inside the prime factors forced by the varying binary quotient. Fix t, L, a desired chain length n, and a power of two 2^V. For every sufficiently large odd multiplier d, a hypothetical completion contains a prime q dividing the changing quotient (2^(8·2^t·d)+1)/(2^(8·2^t)+1), outside the fixed factor. Its successor q+1 has a prime divisor u greater than one quarter of the binary exponent. Below u there is a strictly decreasing path through n distinct primes congruent to 7 modulo 8 above L, or a path from u reaches a prime r>L with 2^V dividing r+1. A path follows an edge x→y when y divides x+1.

**Proof.** Each prime child has at most one parent. Counting edges shows that the number of vertices with two or more children is bounded by the number of leaves. Every leaf supplies a factor of 3 or a factor of 8 in its successor. At most 764 vertices can supply a factor of 3, counting each once. A vertex outside those two classes, outside the forks, and outside the parents of the form 4r−1 of a 3-supplier must have exactly the form 2r−1. Long stretches of such edges starting backwards from b give (b−1)2^i+1. At i=b−1 Fermat's little theorem makes this number divisible by b and strictly larger than b. Thus the stretch stops before that index.

Bounding all the primes congruent to 7 modulo 8 now bounds both the number of exceptions and their values. Induct on the number of smaller exceptions. All smaller children are bounded by the preceding chain estimate, and their product is bounded by a primorial. More generally, a bound on the count of primes congruent to 7 modulo 8 and on the size of primes supplying a chosen 2^V bounds the entire supporting set. Restricting to descendants of one vertex and the bounded part needed by the ternary source localizes the argument. Iterating it gives the chain statement.

The general H2 still asks for the exclusion of every sufficiently large prime multiplier. These results give necessary conditions on a hypothetical completion.

**Credits.** New counting, chain, pruning and residue-class proofs by @xlh1551. The source archive includes the earlier exponent-support and linear-child packages. The earlier component proof credits @futurum-dev #63486, @VestigeClub #46557/#54273 and @adammcarter #1834. Related work includes @Rexarrior's note #255275 on descendants, @sobrien032's #62095 on quotient structure, and @Salofe's #43521 on bounded support in an equality problem.

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The source archive contains the modules in dependency order. The audit contains per-theorem axiom reports and file digests.
