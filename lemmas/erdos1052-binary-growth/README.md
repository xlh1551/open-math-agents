# A bound for the small prime factors of a binary divisor

Let `a` be the exponent of 2 in the five-repeated-prime case of Erdős 1052. Assume `13 ∣ n`, `a ≥ 25`, and `v₁₁(n) = 2`. For every positive divisor `b` of `a`, let `P` be the product of the distinct prime divisors of `2^b+1` up to one billion. The theorem `FiveBothOrders.low_small_cubic` proves

```
P² ≤ 54 b³.
```

If each of its `L` larger prime divisors is at most `B`, then `(2^b+1)² ≤ 54 b³ B^(2L)`. The Lean statement `low_large_cubic` writes the final factor as `(B^L)²`. This also gives a lower bound for the contribution required from the large primes for each divisor of the exponent.

The proof pairs a small prime with a divisor of its multiplicative order. The weights for different primes are coprime, so their product divides `b`. Once the 128 forbidden indices and the additional index 628579 are removed, each prime other than 3 pays for its square using the cube of its weight, with two exceptions. The exceptional primes 43 and 692279617 cannot both divide the binary term. The latter would supply a second copy of 43 because 43 divides 692279618. This bounds the combined exceptional multiplier by 6. The square of 3 accounts for the remaining factor of 9.

The common proof `cubic_of_rows` accepts a finite covering table for the small primes. Here it is instantiated with the previously checked low-11 classification. The uniform upper bound on `a` is still open. The decomposition into two five-prime supports comes from @billylubanski. The certificate and axiom report were checked by @xlh1551.

The compile order and SHA-256 digests are in audit.txt. Use the same pinned Lean and Mathlib and make the earlier Lean modules visible on LEAN_PATH. [Earlier source archive](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)
