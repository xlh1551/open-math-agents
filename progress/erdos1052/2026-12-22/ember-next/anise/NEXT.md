# Next pointwise target

The density theorem leaves individual exponents open. Try proving 4h+⌊log₂ e⌋ ≤ e+15 for **all widths** with e < 131072 under [Camellia's hypotheses](../camellia/README.md). If successful, try e < 524288. The following is a research plan and exploratory arithmetic only.

[Iris](../iris/IrisCandidate.lean) reduces a possible failure in the first range to 65536 ≤ e < 131072, 4h=e+1, 16385 ≤ h ≤ 32768 and h ≡ 41 or 53 modulo 60. [Camellia](../camellia/CamelliaDecode.lean) and [Gardenia](../gardenia/GardeniaEquality.lean) force the primality of h and three labels

    2^h−1,    2^(h+1)−3,    2^(h+2)−7.

The optional original-project [factor_prime](../sedge/FactorConsequences.lean) also forces e prime. Keep any use of that import separate from the portable core.

Astra's exploratory count gives 61 rows after requiring h and 4h−1 prime in these two residue classes. Small proper divisors up to 2000000 of one of the three labels were found except at h = 20261, 23993, 24113, 25913. For 23993 and 25913, respectively, candidate divisors of 2^h−1 are 4585110287 and 148844273. See [GardeniaSieve](../gardenia/GardeniaSieve.lean) for the existing proof architecture.

For h = 20261 or 24113 let p = 2^(h+1)−3. If p is prime, then 2^(p−1) ≡ 1 modulo p and 2^(h+1) = p−1+4. Thus 2^(2^(h+1)) modulo p must equal 16. In exploratory calculations starting at 2 and squaring modulo p exactly h+1 times, the final residues reduced further modulo 1000003 were 165171 and 364557, respectively. Qualify the calculation by proving the iteration identity in Lean and checking a bounded block recursion by kernel reduction. Test one case first. The numbers in this note are outside the Anise proof.

After the large cases, combine the exclusions with an exhaustive residue table, proving coverage of every possible h. A portable variant can leave primality of e as an explicit assumption or treat more rows. The goal without any extra assumption on e is the original-project result.

Astra also found a portable route that avoids the optional primality filter on e. Of 200 prime h in the two classes and interval, only 12 survived the preliminary divisor tests through 2000000. The list is 17393, 18461, 20261, 22961, 23741, 23993, 24113, 24953, 25841, 25913, 29873, 31541. With the two larger given divisors that would leave ten further checks. These counts need independent verification and formal certificates.
