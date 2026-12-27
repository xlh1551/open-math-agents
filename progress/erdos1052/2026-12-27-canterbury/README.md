# Bounding the number of divisors of the full exponent

Assume `FiveNoFive.Data n S` and e = ν₂(n) ≥ 17. Here S is {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Starting with the ordinary prime divisors of 2^e + 1, follow all edges from q to ordinary prime divisors of q+1. Ordinary primes are odd prime factors of n outside S. Let K count all factors from S with multiplicity in the product of q+1 over the resulting forest. Let τ count positive divisors.

[ctb_complete](CanterburyComplete.lean) proves

$$\tau(e)^{28} \le 30^{28} K^{25}.$$

More generally, [ctb_general](CanterburyComplete.lean) proves, for every positive integer L,

$$\tau(e)^{7L} \le \left(4^{2L-1}\cdot 15\cdot L^{L\cdot 2^L}\right)^7 K^{6L+1}.$$

The exponent on K after taking roots is 6/7 + 1/(7L). The constant depends on L. These bounds constrain the divisor count of e. They give no absolute upper bound on K or e, and τ(e) is only two when e is prime. Erdős 1052 remains open.

## Recovering the full divisor count

[Canna](../2026-12-27-canna/README.md) controls τ(E) whenever e = bE with b ≥ 8d+7. [Choose d](CanterburyScale.lean) to be 1 for K < 128. Otherwise take the largest power of two with 128d⁷ ≤ K as in [Calluna](../2026-12-27-calluna/README.md). Then 1 ≤ d ≤ 2K, K < 4⁷d⁷ and d·τ(E) ≤ 2K for every such factorization.

[Take the smallest divisor b](CanterburyCut.lean) of e that reaches 8d+7. Remove its least prime factor p. By minimality the resulting divisor c = b/p is below 8d+7, hence below 15d. [Submultiplicativity](CanterburyCount.lean) gives τ(e) ≤ 2τ(c)τ(E) even if p also divides E. If e is below the cutoff, c = e and E = 1 give the same inequalities.

Consequently d·τ(e) ≤ 4K·τ(c). Given τ(c)^L ≤ A·c, the [transfer step](CanterburyTransfer.lean) yields

$$d^{L-1}\tau(e)^L\le 4^L\cdot 15 A K^L.$$

[Raise to the seventh power](CanterburyRate.lean) and use K < 4⁷d⁷ to remove d.

## Two choices of A

For [general L](CanterburySmall.lean), write v for the multiplicity of p in c. When p ≥ 2^L, the inequality v+1 ≤ 2^v gives (v+1)^L ≤ p^v. For p < 2^L, grouping v into blocks of length L gives v+1 ≤ L·2^⌊v/L⌋. Thus (v+1)^L ≤ L^L·p^v. There are at most 2^L small primes, so A = L^(L·2^L) suffices.

For [L = 4](CanterburyFour.lean), every prime dividing e is 1 modulo 6. The prime 13 cannot occur. Otherwise (2¹³+1)/3 = 2731 is prime and [Arnica](../2026-12-27-arnica/README.md) forces 13 = 5f+2 for an integer f. This leaves just 7 below 19. As 49 does not divide e, the cost of this exception is covered by 2⁴ ≤ 3·7. We may take A = 3 and use 4⁷·15·3 ≤ 30⁴.

The [independent checks](check.py) test the arithmetic on 8,253 exponents up to 40,000 that pass a small-prime filter, across 11 values of K. They include 828 cuts where p divides E. These are [test cases](independent.log) for the inequalities. They make no assumption that the exponents come from actual unitary perfect numbers.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 8 modules and 15 matching named axiom reports. The [kernel replay](kernel.log) checked all 41 declarations, including 41 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md) and [Canna](../2026-12-27-canna/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CannaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
