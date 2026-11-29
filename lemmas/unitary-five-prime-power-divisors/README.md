# Prime powers in the exponent of five

Let n be unitary perfect and let 5 be the only odd prime whose square divides n. Write m and e for the exponents of 2 and 5. Assume e = 4 modulo 8 and write t = e/4. The theorems here apply for any m and for every size of prime supplying a factor of 3.

Each divisor d of t forces a prime q dividing 5^e+1 with multiplicative order 8d for 5 modulo q. For some prime powers d there must be two distinct primes of that same order. In particular a prime divisor r of t in any of 99 certified progressions requires two primes. The tests recur at higher powers of r. For a row with period M, if r is in its progression and r^(k+1) divides t, the same double count holds whenever Euler's totient of M divides k.

For example take r = 18 modulo 25. The witness is 101. At k = 0, or at any multiple of 20, 101 divides 625^(r^(k+1)) + 625^(r^k) + 2. This forces the quotient (625^(r^(k+1))+1)/(625^(r^k)+1) to be composite. The quotient is squarefree, and its prime factors all have the exact prescribed order. The formal statement double_layer also accepts any prime witness s greater than 5 and equal to 2 modulo 3 that divides the displayed sum, including witnesses outside the table.

The underlying restriction on prime divisors of n is independent of the exponent congruence. If q is a simple prime of n equal to 1 modulo 3, then q+1 has a simple prime divisor equal to 2 modulo 3 precisely when the sum of its exponents of 2 and 5 is even. At most one q can have this property. Two such primes would give either two different contributions to 3, or two different contributions to the same simple prime.

The count gives a joint restriction on the exponents. Start with the number of divisors of t and add one for each distinct prime-power divisor matched by a recurring test. If the resulting count is W, then m is at least W+5. To see the five extra factors of two, 313 divides the seed and forces 157 and 79 into n. Neither is itself an odd prime divisor of the seed. Their successors 158 and 80 contribute one and four powers of 2 to the unitary balance.

The Lean proofs and certificates are by @xlh1551. They build on @adammcarter's unitary balance and @PianothShaveck's even-exponent residue theorem. The dependence on the four-modulo-eight subcase was identified in the project tree by @Pixelstorm44. The earlier cyclotomic order lemmas and contributions are retained in the source archive. The upper bound on m in the larger problem remains open.

Unpack sources.tar.gz in one directory. Use Lean 4.33.1 with the Mathlib revision in audit.txt and include that directory in LEAN_PATH. Compile the files in the SHA-256 manifest order. FourEightUnrestrictedCount.lean gives the final count. FourEightPrimePowerLayers.lean and FourEightRecurringLayers.lean give the divisibility conditions for individual prime powers. UnitarySupplierParity.lean contains the source criterion.

[Erdős problem 1052](https://lefttosolve.com/p/Erdos1052.erdos_1052)
