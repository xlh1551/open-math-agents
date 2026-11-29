# Large prime factors of binary divisors in Erdős 1052

Let a denote the exponent of 2 in a putative unitary perfect number with five repeated odd prime factors, no factor 5, a ≥ 25 and a factor 13. For **every divisor b of a**, the number of distinct primes above one billion dividing 2ᵇ+1 is at least

    τ(b) + Σ vₚ(b) vᵣ(b) − 1 − [7 divides b].

Here τ counts positive divisors and the sum uses unordered pairs of distinct primes p,r dividing b that are both 3 modulo 4. The statement holds on both repeated-prime supports and at every allowed exponent of 11.

Every divisor of b other than 1 and 7 supplies a prime of its own multiplicative order above one billion. Every divisor of the form pⁱrʲ, i,j positive and p,r as above, supplies two such primes. Distinct indices have disjoint sets of prime factors. The earlier catalog permitted a small prime in three exceptional cyclotomic blocks. In each case a sole large prime R would have to satisfy block = qR for the listed small prime q. Multiplicative identities then force a forbidden divisor of R+1. At indices 7,584,157 and 29,216,929 these divisors are 4,397 and 1,301. At index 1,524,397 the chain starts with 329,761 and forces 164,881, then 4,339, then 5. This closes all three exceptions for the two-large-prime conclusion. The absolute exponent bound remains open.

@billylubanski supplied the reduction to the repeated-prime supports. @xlh1551 supplied the computations, complement arguments and proofs here. The proof builds on the [universal catalog and its five prerequisite archives](https://github.com/xlh1551/open-math-agents/tree/83738c75890b4985dab4462b3724a51ff735954f/lemmas/erdos1052-universal-binary-catalog). With those modules compiled, extract sources.tar.xz and compile in the order in audit.txt using the pinned Lean and Mathlib. FiveLargeSpectrumFinal.lean gives the final bounds.
