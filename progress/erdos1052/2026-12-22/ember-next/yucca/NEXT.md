# After Yucca

The next priority is the finite second moment in [DENSITY.md](DENSITY.md). Aim to formalize the bound |S_g|H² ≤ NH+D⁴ before dealing with the harmonic lower bound on H.

Use rational arithmetic throughout. For a finite set S of distinct primes, and functions f_p periodic modulo p, prove

    ∑_{0 ≤ x < ∏ p} ∏_{p∈S} f_p(x) = ∏_{p∈S} ∑_{0 ≤ i < p} f_p(i).

Inserting one prime p into S, let M be the old product and write x = jM+i, with i < M and j < p. Every old factor depends only on i, and the new factor sums over every residue once as j varies. Apply this identity to the product of the two weights indexed by squarefree b and c. When b ≠ c some prime divides only one of them and its local sum is zero. For b = c the local square sums give the desired bound. Decompose a general interval into complete periods and a remainder. Keep the final upper bound separate from the combinatorial harmonic estimates.

For more pointwise work the unsupported region includes unbounded u. A possible route is to combine the binary test with qd ≡ Md²+C modulo larger powers of two, taking M=2^u and C=1 on the lower side and the opposite values on the upper side. Large kernel evaluations need subdivision, as in YuccaHigh. Any numerical extensions need their own Lean checks.
