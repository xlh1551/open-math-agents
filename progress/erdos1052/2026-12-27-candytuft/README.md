# Two intervals for each normalized divisor factor

Let e = bE be odd with b ≥ 5 and 2^e + 1 squarefree. For i dividing E, write P(i) for the product of primes r dividing 2^e + 1 at which (−2)^b has order i. Put Q = P(i)/2^(b·φ(i)), as in [Cananga](../2026-12-27-cananga/README.md).

[The result](CandytuftComplete.lean) supplies an odd divisor h of i such that, with Y = 2^(b·h), one of these two inequalities holds.

* **1 < Q ≤ 1 + 2/Y**
* **1 − 1/Y < Q < 1 − 16/(21Y)**

Both inequalities on the second line are strict. This precision matters for comparing a deficit with the sum of the weights of terminal primes in the restricted Erdős 1052 problem. These estimates alone leave the odd cost and the prime index unbounded.

## Why the first correction controls the product

Cananga writes Q as the product of (1 + 2^(−b·j))^μ(a) over a·j = i, where μ is the Möbius function. Omit factors with μ(a) = 0. The remaining first coordinates a are squarefree and divide the product A of the distinct primes of i. The pair (A,h) with h = i/A occurs. Every other surviving j is an odd multiple of h strictly larger than h, so j ≥ 3h. No two pairs have the same second coordinate. See [the leading term](CandytuftRadical.lean).

For a finite set of distinct indices j ≥ t, [the tail estimate](CandytuftTail.lean) bounds the product of 1 + 2^(−b·j) by 1 + 4·2^(−b·t). To see the induction step, remove the smallest j. Set v = 2^(−b·j). The remaining product is at most 1 + v because 2^b ≥ 4. Multiplying by 1 + v gives at most 1 + 4v.

Each factor and its reciprocal are bounded by the corresponding unsigned factor. Thus [the factorization](CandytuftFactor.lean) gives Q = (1 + 1/Y)^σ · R for σ = ±1, where R and 1/R are both at most 1 + 4/Y³.

Finally Y ≥ 32. Put v = 1/Y. In the negative case, (1−v)(1+v)(1+4v³) < 1 and 1+4v³ < (1+v)(1−16v/21). They yield both strict endpoints. [The rational inequalities](CandytuftWindow.lean) also cover the positive case.

## Independent checks

[Exact arithmetic](check.py) tests both extremes allowed for R at each integer Y from 32 through 1024. It also computes the signed correction product directly for odd i through 511 and b in {5, 7, 15, 31}. The [1024 products](independent.log) include 520 above one and 504 below one. This second test exercises the Möbius products independently of the squarefreeness assumption used to identify them with Q.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 12 matching named axiom reports. The [kernel replay](kernel.log) checked all 16 declarations, including 14 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md) and [Cananga](../2026-12-27-cananga/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CanangaInvert and its imports already available, use `PREBUILT=1 bash verify.sh`.
