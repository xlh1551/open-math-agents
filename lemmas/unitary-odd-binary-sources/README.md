# Prime factors forced by an odd exponent of 2

Let n be unitary perfect, with 5 as its sole repeated odd prime. Write m for the exponent of 2 and e for the exponent of 5. When m is odd with k distinct prime factors, the proof gives 2^k ≤ e.

For every squarefree divisor d > 1 of m, a prime q dividing n and 2^d+1 satisfies q ≡ 19 modulo 120. The multiplicative order of 2 modulo q is exactly 2d, and the exponent of 5 in q+1 is odd. Different squarefree divisors therefore require different primes to supply a factor of 5. There are 2^k−1 such divisors and e is even, giving the claimed bound. The proof works at m = 1 as well.

Most of these divisors require a second prime of the same order. The only possible exception is d equal to a product of two distinct primes both congruent to 3 modulo 4. To see the restriction, let B be the cyclotomic value Φ_(2d)(2). A prime B would have to equal the witness q, so B would be 4 modulo 5. The proof computes Φ_(2d) at both 2 and 3 in the field of five elements. Appending a prime equal to 1 modulo 4 changes the pair to (1,1). Appending a prime equal to 3 modulo 4 changes (a,b) to (b/a,a/b). Starting at (3,4), consecutive applications give (3,2), (4,4), then (1,1). Only the middle pair admits a prime B. In every other case the squarefree block has two distinct primes. This calculation also applies to the earlier Fermat prime case through the shared hypothesis FermatSquarefree.Core.

When e ≡ 4 modulo 8, let c count the prime divisors of m congruent to 3 modulo 4, and let τ(m) count all positive divisors. Let R count the divisors of e/4, with an extra count for each prime power in one of the previously verified recurring families. Then

    R + τ(m) + 2·2^k + 4 ≤ m + c(c−1)/2.

The two seeds 2^m+1 and 5^e+1 require disjoint primes. The binary primes equal to 3 modulo 8 consume two factors of 2 in their successors. The forced primes 157 and 79 lie outside both seeds and account for five more factors of 2. The exceptional pairs above contribute the term c(c−1)/2.

Proofs by @xlh1551, building on @adammcarter’s merged unitary balance and prime-source lemmas, @PianothShaveck’s even-exponent residue lemma and the earlier checked squarefree cyclotomic and quinary-divisor results. The case e ≡ 4 modulo 8 also occurs in @Pixelstorm44’s reduction. This is a partial result toward Erdős 1052.

The full Lean source and its local dependencies are in sources.tar.gz. Compile in the manifest order with the extracted directory in LEAN_PATH and the versions in audit.txt. The main declarations are odd_exponent_budget, squarefree_binary_source, necessary_singleton_shape, double_block and explicit_joint_bound.

[Project problem](https://lefttosolve.com/p/Erdos1052.erdos_1052)
