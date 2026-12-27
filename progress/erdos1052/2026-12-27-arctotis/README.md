# Counting roots and children of charged vertices

In the two restricted cases of `FiveNoFive.Data n S`, let e = ν₂(n). Start with the original forest of ordinary prime factors of 2^e+1 and their successors, as in [Aphelandra](../2026-12-27-aphelandra/README.md). Erase 3 to get V. Write

* R for the number of vertices of V having no parent in V.
* c(q) for the number of primes in V dividing q+1.
* K for the total multiplicity of the factors in S across all q+1 in the original forest.
* M for the number of vertices q of V such that q+1 is a power of two.

A vertex q **pays** when some z in S divides q+1. For every subset Y of paying vertices in V, [arc_budget](ArctotisBudget.lean) proves

**R + ∑_{q ∈ Y} c(q) ≤ K + M.**

Selected vertices can be ancestors of one another. The sum includes every child, even if its own children also contribute. In particular, [arc_paid_root](ArctotisComplete.lean) shows that if e ≥ 17, some paying root r satisfies R + c(r) ≥ 2. Therefore V has at least two vertices, K ≥ 1 and K + M ≥ 2. The argument imposes no upper bound on K or M. A uniform upper bound on e in the two cases remains open.

## Proof

[Imports](ArctotisImports.lean) collects the earlier definitions and short lemmas needed for a portable replay. Distinct ordinary vertices cannot have a common ordinary child, so the sum of child counts over V is exactly |V| − R. [Terminal](ArctotisTerminal.lean) shows that every unpaid vertex with no children must be counted by M. Indeed each odd prime dividing q+1 either belongs to S or occurs among the children. The erased prime 3 cannot divide q+1 for q in V.

At a selected vertex its payment covers one unit and all its children count on both sides of the local inequality. At each unselected vertex a child, a payment or a Mersenne vertex contributes at least one. Sum these inequalities and cancel the total number of edges.

[Roots](ArctotisRoots.lean) shows that every prime factor of 2^e+1 except 3 is a root. Take an initial prime t ≥ 13 dividing e as in Aphelandra. If (2^t+1)/3 is composite, squarefreeness gives two distinct roots, including one paying root. If the quotient is prime q, [Single](ArctotisSingle.lean) shows that 11 divides q+1. For t = 5f+2 the prime factors of 2^f+1 other than 3 give at least one child of q. Apply the inequality with the singleton consisting of the paying root in either case.

## Verification

[check.py](check.py) tests all 874 forests with up to six vertices numbered with each parent before its children. There are 556,168 labellings by unpaid, paid, and paid and selected, including 131,140 equality cases. The [tests](independent.log) also check the shifted divisibilities for 206 small prime values of f. These tests do not assume any example satisfies Data.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 21 matching named axiom reports. The [kernel replay](kernel.log) checked all 52 declarations, including 45 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md) and [Aphelandra](../2026-12-27-aphelandra/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AphelandraComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
