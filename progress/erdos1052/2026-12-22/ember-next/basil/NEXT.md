# Next pointwise target after Basil

**Exploratory only.** [explore.py](explore.py) checks arithmetic for a proposed extension to e < 524288. The current Lean result in this directory ends at e < 131072. The new interval still has 4h = e+1 on any failure. The upper threshold is the final one covered by this implication from Iris.

## Candidate coverage

For 32769 ≤ h ≤ 131072, h ≡ 41 or 53 modulo 60, there are 3276 rows. The first pair is 32801 and 32813. For each row try these exclusions in order.

* A proper divisor of h handles 2163 rows.
* A multiple of 7 at e = 4h−1 handles 173 rows by [reed_exclude](../reed/ReedData.lean) on a PoppyBad witness. A divisor of e congruent to 2 modulo 3 handles 392 further rows by exists_prime_mod3 and FiveNoFive.index_one_mod_six.
* Proper divisors through 2000000 of the three labels handle 510 rows. The counts for L₀, L₁ and L₂ are 8, 278 and 224.

The remaining 38 rows reduce as follows. The explicit witnesses are in the Python file. This checks divisibility and arithmetic conditions, without importing the subsequent conclusions into Lean.

* 19 more divisors of L₀ and eight divisors of 2^e+1 congruent to 2 modulo 3 leave eleven rows. For the latter use FiveNoFive.binary_divisor_residue in FiveNoFiveSupply, or its proof from exists_prime_mod3, seed, repeated_avoids_seed, to_n and bad_residue. The divisor need not be prime.
* The larger parent divisors in explore.py cover h = 48221, 64601, 67421, 67901, 105953, 110261, 116381. This leaves only 53813, 71741, 87221 and 109073. Use a 38-bit divisor payload and split the table into blocks as needed. Verify all rows in Lean.

## Four remaining heights

The simplest logical route is [Basil's Fermat test](BasilFermat.lean), in separate modules. Try e < 262144 first, which only needs h = 53813 of these four. Monitor memory on full upstream imports. To reduce peak memory, compose multiple checked blocks of the iteration using intermediate residues, or certify that the following prime chains are impossible.

Each chain begins with a prime dividing 2^e+1. Each next prime divides the preceding prime plus one. These primes are outside both possible sets S in Data.shape. Apply FiveNoFive.seed and to_n, then simple and shift to propagate membership in the prime factors of n. Use bad_residue or Data.noFive at the end.

| h | Chain |
|---:|---|
| 53813 | 174763 → 43691 |
| 71741 | 1753 → 877 → 439 → 5 |
| 109073 | 353647013617 → 176823506809 → 5 |

This leaves h = 87221. A similar chain for h = 105953 appears in explore.py but its explicit divisor of L₁ suffices. The global logarithmic inequality, cost bound and Erdős 1052 still require different arguments.
