# Cost one is impossible in the finite prime test

For either support S, [ast_result](AstrantiaResult.lean) proves

**T ∈ ascCandidates S p ⇒ 2 ≤ oddCost S T.**

Here S is {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. The [test](../2026-12-27-asclepias/README.md) depends only on S and the prime index p. The result applies even without an integer n giving rise to T. In particular there is no assumption that 13 divides n.

## Consequences for the descent

Suppose `FiveNoFive.Data n S` holds and e = ν₂(n) ≥ 17. Write K for the total multiplicity of primes from S in the product of q+1 over the original binary forest. The [four consequences](AstrantiaComplete.lean) include the following.

* **K ≥ 2** and a prime p ≤ e from the descent satisfies **e ≤ p^(2^(K−2))**. The previous uniform exponent was 2^(K−1). The proof uses the bound 2^(K−oddCost S T) from Asclepias.
* With K ≤ A, the inequality e > B^(2^(A−2)) forces such a prime p > B.
* At K = 2, the index cannot decrease. Thus e itself is prime, U(e) = (2^e+1)/3 is composite and a set of cost exactly two passes the test at e. The test also requires U(e) to be squarefree.
* A composite e or a prime U(e) forces K ≥ 3.

The argument leaves open cost two and higher costs. It gives no uniform cap on K and does not settle Erdős 1052.

## Why the last configuration fails

For a set V write X(V) = ∏_{q ∈ V}(q+1) and R(V) = ∏_{q ∈ V} q/(q+1). The cost counts prime factors in S, with multiplicity, in X(V). A passing set must have positive cost. Assume the cost equals one. The required root r ≡ 3 modulo 8 then uses the entire cost through a factor z of r+1, where z is 11, 17, 41 or 53.

[Price](AstrantiaPrice.lean) gives p ≥ 31 and p ∣ r−1. For z = 53, the three smaller possibilities 211, 1483 and 2755 fail the order or primality check, so r ≥ 4027. Write j = ν₂(X(T)). The [balance equation](AstrantiaRatio.lean) gives R(T) = (2^p+1)/(3z·2^j).

Remove r to get V. [Cancellation](AstrantiaFree.lean) gives X(V) ∣ 2^j·∏_{q ∈ V} q. Each odd prime factor of a successor q+1 therefore occurs just once across these successors and belongs to V. In a subset W of V, call q a leaf if no member of W divides q+1. [Weights](AstrantiaWeight.lean) give

**1 − R(W) ≤ 2 ∑_{q a leaf of W} 1/(q−1).**

Applied to V, this shows R(T) > 1/2. Thus 4 ≤ d = p−j ≤ 8. Put x = 2^d/(3z) and H = 1+2^(−31). We need x < R(T) ≤ Hx.

Take D to consist of the vertices of V below 512. In V ∖ D a leaf is either a Mersenne prime or has a child s in D that does not divide X(D). If h is the number of such available children, [the tail estimate](AstrantiaTail.lean) bounds the total leaf weight by h/511 + 8/(21·512). Using the lower bound on r, this gives a test involving just D, z and d.

[Three rounds of divisibility checks](AstrantiaSift.lean) reduce the 45 possible small primes to ten. The [kernel computation](AstrantiaTable.lean) and [its application](AstrantiaLow.lean) leave only **D = {7, 13, 127}, z = 53, d = 7**.

Now separate 1663 if it is present. The available children are 13 and 127 without 1663, or 1663 and 127 with it. [Cutoff](AstrantiaCutoff.lean) and [Sharp](AstrantiaSharp.lean) bound the two possible contributions separately. With 1663 removed the corresponding denominators are at least 32767 each. In its absence they are at least 3300 and 32767. The Mersenne contribution is at most 8/(21·2048), since 2047 is composite. In both cases [the final lower bound](AstrantiaResult.lean) exceeds the required upper bound 128H/159.

## Verification

[check.py](check.py) independently runs the small-prime sieve and tests all 1,024 subsets. Of the 42 that meet the product divisibility condition, one gives a surviving triple. The script checks both remaining branches using exact fractions. Each lower bound exceeds 128H/159 by more than 38/1,000,000. The [arithmetic log](independent.log) records both gaps. The Lean proofs establish the contradiction independently of this script.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 13 modules and 54 matching named axiom reports. The [kernel replay](kernel.log) checked all 165 declarations, including 146 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md) and [Asclepias](../2026-12-27-asclepias/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AsclepiasComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
