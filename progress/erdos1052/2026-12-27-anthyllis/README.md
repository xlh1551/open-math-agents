# Restrictions on exponents with a single prime quotient

Assume `FiveNoFive.Data n S`, write e for the exponent of 2 in n, and suppose

    e ≥ 17,    2^e + 1 = 3q,    q prime.

[AnthyllisIndex](AnthyllisIndex.lean) proves that e is prime and e = 5f+2 for an integer f ≥ 3 **every divisor of which is 1 modulo 6**. The proof needs neither a bound on the odd cost nor the CamelliaFree condition. It follows that at every prime 8192 ≤ p < e, residue 0 is impossible for e, and residue 2 is also impossible when p ≡ 2 modulo 3.

This is a necessary condition for the indicated branch of Erdős 1052. It leaves open both the existence of these n and the case of composite (2^e+1)/3.

## Arithmetic of the shift

[Base](AnthyllisBase.lean) uses the divisibility 2^a+1 ∣ 2^b+1 for divisors a of odd b. A proper divisor a > 1 of e would make (2^a+1)/3 a nontrivial proper divisor of q. For b = e−2 the identity

    3(q+1) = 4(2^b+1)

transfers divisibility information to q+1. [Factor](AnthyllisFactor.lean) extends the earlier Twig and Birch arguments to all divisors a of b. When a ≡ 5 modulo 6, the quotient (2^a+1)/3 is 2 modulo 3. It has a prime factor of that residue, which must lie in the repeated support by the successor and residue conditions. Of the possibilities 11, 17, 41 and 53, only 11 can divide 2^a+1 for odd a, forcing 5 ∣ a. This applies first to b itself. Also 25 cannot divide b, since 251 ∣ 2^25+1 would force an impossible support factor. It follows that no divisor of f = b/5 can be 5 modulo 6, and f is coprime to 6.

## A product for the sieve

Let P be the set of primes from 8192 through 2^(62s). For each p let a(p) count the excluded residues above, equal to 1 or 2. Put λ(p) = a(p)/(p−a(p)). For a positive integer Z divisible by every prime through 2^64, set δ(Z) = ∏_{p ∣ Z, p prime} (1−1/p). [AnthyllisComplete](AnthyllisComplete.lean) proves for every natural s

    s³ δ(Z)⁴ ≤ (∏_{p ∈ P} (1+λ(p)))².

[Roots](AnthyllisRoots.lean) constructs the two roots of t²+t+1 when p ≡ 1 modulo 3 using a generator of the units modulo p. With q(p) denoting the root count, [Euler](AnthyllisEuler.lean) gives the local inequality

    (1+1/p)⁴ ≤ (1+q(p)/p)(1+λ(p))².

[Lower](AnthyllisLower.lean) bounds ∏(1+1/p) below by 20s δ(Z) via [Alyssum](../2026-12-27-alyssum/README.md). [Andromeda](../2026-12-27-andromeda/README.md) bounds the product of the root factors above by 4096·31s. The two estimates give the claim since 4096·31 ≤ 20⁴. A count of possible exponents still requires a sieve estimate.

## Verification

[check.py](check.py) checks the modulo-nine and repeated-support calculations at 10,000 exponents. It tests the necessary divisor conditions on primes e ≡ 1 modulo 6 between 19 and 50,000. Of those, 386 pass and 2,168 are excluded. Passing this test does not produce a witness. The [independent run](independent.log) also enumerates the roots at 201 primes in [8192,10000] and checks the local inequalities and their product exactly.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 21 matching named axiom reports. The [kernel replay](kernel.log) checked all 64 declarations, including 62 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md) and [Angelica](../2026-12-27-angelica/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AngelicaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
