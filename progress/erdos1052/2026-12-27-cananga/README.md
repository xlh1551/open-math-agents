# Separating the factors of 2^e + 1 by divisors

Write e = bE with e odd, and suppose 2^e + 1 is squarefree. For each i, let P(i) be the product of the primes r dividing 2^e + 1 for which (−2)^b has multiplicative order i modulo r. An empty product is one. Define

* U(a) = (2^a + 1)/3 for odd a,
* Q(i) = P(i)/2^(b·φ(i)), where φ is Euler’s totient function,
* C(j) = 1 + 2^(−b·j).

[CanangaProduct](CanangaProduct.lean) gives **∏_{i ∣ j} P(i) = 2^(b·j) + 1** for each j dividing E. In particular P(1) = 2^b + 1 and

**U(b) · ∏_{i ∣ E, i > 1} P(i) = U(e).**

[CanangaInvert](CanangaInvert.lean) gives an exact formula for each normalized factor, using the Möbius function μ. For i dividing E,

**Q(i) = ∏_{a·j = i} C(j)^μ(a).**

These results use only the oddness and squarefreeness assumptions above. The next question for the restricted Erdős 1052 problem is whether each nontrivial divisor forces a separate contribution to the odd cost of the binary forest. The product formulas alone give no such lower bound.

## Proof

[CanangaOrder](CanangaOrder.lean) proves that the order divides j exactly when r divides 2^(b·j)+1, since b·j is odd. This smaller number divides 2^e+1. Each prime has a unique order, so the corresponding sets of primes are disjoint. Squarefreeness lets us recover the smaller number by multiplying these primes once each. Taking j = E and cancelling 3 in the factor with i = 1 gives the identity for U.

Since ∑_{i ∣ j} φ(i) = j, division by 2^(b·j) gives ∏_{i ∣ j} Q(i) = C(j). The divisors of E form a set closed under taking divisors. Multiplicative Möbius inversion on that set gives the final identity over the rationals.

## Example

For b = 1 and E = 35 the ordered factors are P(1) = 3, P(5) = 11, P(7) = 43 and P(35) = 24214051. In particular Q(35) = C(35)·C(1)/(C(5)·C(7)). The [independent script](check.py) tests all odd exponents through 55 for squarefreeness and calculates the orders by direct enumeration. It [checks](independent.log) 39 decompositions and 64 inversion identities across the 18 squarefree cases.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 3 modules and 12 matching named axiom reports. The [kernel replay](kernel.log) checked all 19 declarations, including 15 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md) and [Calluna](../2026-12-27-calluna/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CallunaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
