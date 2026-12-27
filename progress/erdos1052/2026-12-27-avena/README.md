# Every passing set has odd cost at least three

For any T passing the [finite prime test](../2026-12-27-asclepias/README.md), [avn_result](AvenaComplete.lean) proves

**∑_{s ∈ S} ν_s(∏_{q ∈ T}(q+1)) ≥ 3.**

The two possible supports are {11, 17, 19, 41, 79} and {11, 17, 19, 53, 79}. Multiplicities count, so this need not require three distinct members of S. The conclusion holds for the local test alone, even if we have no integer n producing T.

## Consequences for the original forest

Assume `FiveNoFive.Data n S` and e = ν₂(n) ≥ 17. Write K for the same count with T replaced by the original binary forest `sourceForest n S 2`. Let U(p) = (2^p+1)/3. The [descent consequences](AvenaComplete.lean) are as follows.

* **K ≥ 3.** There is a prime 31 ≤ p ≤ e with p ≡ 1 modulo 6, `ArnSeed n S p`, U(p) composite and **e ≤ p^(2^(K−3))**. The bound follows from the local cost in the Asclepias descent.
* If K ≤ M and e > L^(2^(M−3)), the prime can be taken larger than L.
* When K = 3, equality p = e follows. In particular e is prime and a set of cost exactly three passes the test at e.
* If e is composite or U(e) is prime, then K ≥ 4.

The argument gives no upper bound on K. The existence of passing sets at higher cost and Erdős 1052 remain open here.

## Closing every branch

[Aurinia](../2026-12-27-aurinia/README.md) proves that any cost-two candidate yields one of 121 rows (z,A,k) at cutoff 2^7. The row records a chosen charge z, the remaining primes A, and a power of two 2^k in the balance equation. Each step doubles the cutoff. A real candidate would have to enter through its designated root or continue to a valid successor.

[Tree](AvenaTree.lean) expresses these two checks directly with finite sets. [Products](AvenaProducts.lean) and [List](AvenaList.lean) give the faster implementation used in the certificates. To enumerate subset products up to H, omit the first entry q or include it and recurse with bound ⌊H/q⌋. For a cutoff B = 2^b the two product bounds are 2B for ordinary successors and ⌊2B/(4z)⌋ for root entry. The theorem `avn_products` proves coverage for every subset of the support with product in range.

Each successful recursive call rules out root entry and requires success for every successor passing the transition tests. At depth zero the check always fails. By induction, [avn_list_live](AvenaList.lean) proves that a real state cannot pass this check at any depth. Thus a wrong choice of depth cannot make a false exclusion succeed.

| Certificates | Starting rows | Depths |
| --- | ---: | --- |
| [Short](AvenaShort.lean) | 78 | 2 |
| [Medium](AvenaMedium.lean) | 28 | 4 |
| [Long](AvenaLong.lean) | 9 | 6, 8 |
| [Deep](AvenaDeep.lean) | 3 | 12, 14 |
| [West](AvenaWest.lean) | 1 | 26 |
| [North](AvenaNorth.lean) | 1 | 18 |
| [East](AvenaEast.lean) | 1 | 30 |

For each row, [avn_from_list](AvenaMatch.lean) takes an equality of supports and a Boolean check, both proved by `decide +kernel`. [avn_all](AvenaComplete.lean) covers the entire initial table. The resulting contradiction gives `AurReach 7 ∅` by removing impossible starting rows. Together with the [earlier exclusion of cost one](../2026-12-27-astrantia/README.md), this proves the uniform lower bound.

The [independent calculation](check.py) compares ordinary trial division with the two modular tests, and full subset enumeration with bounded product generation. From cutoff 128 it visits 2,370 states with 64,694 subsets in the unpruned product enumeration. It [matches](independent.log) all 121 Lean inputs and depths. Lean uses none of these counts as hypotheses.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 13 modules and 148 matching named axiom reports. The [kernel replay](kernel.log) checked all 454 declarations, including 422 theorem declarations with no omitted proofs. The replay excluded these compiler-generated partial recursion helpers, `FiveSeedForest.avnTree._unsafe_rec`, `FiveSeedForest.avnProducts._unsafe_rec`, `FiveSeedForest.avnSubs._unsafe_rec`, `FiveSeedForest.avnListTree._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md) and [Aurinia](../2026-12-27-aurinia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AuriniaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
