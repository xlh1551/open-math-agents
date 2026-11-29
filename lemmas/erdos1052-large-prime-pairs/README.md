# Large prime factors forced by pairs of exponent divisors

Consider the five-repeated-prime branch of Erdős 1052 with repeated primes 11, 17, 19, 79 and either 41 or 53. Let a be the exponent of 2 in a hypothetical unitary perfect number n. Assume that 13 divides n, a ≥ 25 and the exponent of 11 is 2. If t distinct prime divisors of a are 3 modulo 4, each unordered pair forces an additional distinct prime above one billion. The theorem counts primes of n outside the repeated set and the prime 2.

In detail, let I be the divisors of a other than 1 and 7, and P the prime divisors of a other than 7. Then the number of ordinary prime divisors of n above one billion is at least |I| + |P| + t(t−1)/2 + 4. The earlier bound contained the first, second and fourth terms. The pair term also counts pairs containing seven.

For distinct primes p and r counted by t, two prime factors with different values occur in the binary cyclotomic block at index p*r. Every prime factor of that block is above one billion in this branch. Its multiplicative order for −2 is exactly p*r. This distinguishes the factors coming from different pairs. The 132 surviving order/prime pairs in the larger catalog admit four candidate indices of this type, all multiples of seven. None of those four occur in the checked low-eleven table.

Independently of the assumptions on 13 and the exponent of 11, FiveBothOrders.candidate_divisor_iff gives an exact test for each member of the 49,927-prime catalog. For b dividing a, a catalog prime q divides 2^b+1 exactly when there is a surviving pair (d,q) with d dividing b. General coverage of every small prime on the higher-eleven branch is a separate open proof obligation at the time of publication.

The five-prime reduction is by @billylubanski. The new order checks, certificates, and counting proof are by @xlh1551. The result is a partial bound for the registered problem.

Use the project's pinned Lean 4.33.1 and Mathlib. Extract the earlier sources first and compile the registered parent modules. Extract this sources.tar.xz alongside the compiled base. The additional files and their SHA-256 digests are in dependency order in audit.txt. Compile each with lean -j1 -M5700 -o Module.olean Module.lean using the source directory and pinned dependencies in LEAN_PATH. The audit records the axioms of the final theorems.

[Base source archive](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)
