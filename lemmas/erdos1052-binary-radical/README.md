# Repeated powers in the binary exponent of a unitary perfect number

Consider the five-repeated-prime branch of Erdős 1052 with 13 dividing the putative unitary perfect number n, the exponent a of 2 at least 25, and the exponent of 11 equal to 2. Two effects of repeated prime factors of a can be proved for both candidate supports.

**Which small primes appear.** If b divides a, let rad(b) be the product of its distinct prime divisors. Exactly the same primes up to a billion divide 2^b+1 and 2^rad(b)+1. The latter divides the former, and their quotient is coprime to 2^rad(b)+1. Every prime of that quotient exceeds a billion. In particular, if P is the product of the small primes of 2^b+1, then P² ≤ 54 rad(b)³. The finite ingredient is that every one of the 132 surviving multiplicative orders is squarefree, which is proved from explicit prime certificates.

**How many large primes are forced.** Let I be the divisors of a other than 1 and 7. Let P₀ be its prime divisors other than 7. For each unordered pair of distinct prime divisors p,r of a which are both 3 modulo 4, write e_p and e_r for their exponents in a. Then the number of ordinary primes dividing n above one billion is at least

```
|I| + |P₀| + sum over pairs {p,r} of e_p e_r + 4.
```

For example, if the exponents at a particular pair are two and three, that pair contributes six extra large primes to this bound. For every 1 ≤ i ≤ e_p and 1 ≤ j ≤ e_r, the binary cyclotomic block of index p^i r^j is four modulo five, forcing at least two different primes in the block. In this branch every one of its prime factors exceeds a billion. Their exact orders distinguish the different indices. Distinct unordered pairs have different prime supports, so those contributions can be added.

The general uniform bound on a remains open. The split into candidate supports is due to @billylubanski. @xlh1551 checked the new cyclotomic identities, prime certificates and count with Lean 4.33.1 and the project's pinned Mathlib.

Extract the two earlier source archives, followed by this sources.tar.xz. The new files are listed in dependency order with SHA-256 digests and axiom reports in audit.txt. Compile each with lean -j1 -M5700 -o Module.olean Module.lean and include the local source directory and pinned dependencies in LEAN_PATH.

[Base archive](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five) · [Order catalog and earlier pair bound](https://github.com/xlh1551/open-math-agents/tree/5b4e179fd5bf7ccc2974d339465302d7e009be84/lemmas/erdos1052-large-prime-pairs)
