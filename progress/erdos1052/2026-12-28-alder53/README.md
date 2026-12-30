# Two congruences for the odd part of a shift

The [Ajuga53 bound](../2026-12-28-ajuga53/README.md) gives at most 19 ordinary outside roots under FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. To investigate 18, one can reserve 19 roots and run an ordered search. This package proves the arithmetic and factorization lemmas needed to shorten that search. **The bound of 18 is still open.**

## Why most products can be skipped

Use the [ordered state](../2026-12-28-agave53/Agave53Complete.lean) with h ordinary primes remaining, a guaranteed minimum of k roots, remaining budget j and unreduced ratio x/y. Consider h ≤ k+1. Write the next prime as p = 2^i w − 1 with w odd. The [class lemma](Alder53Classes.lean) assumes the resulting child state, h > 0, 1 ≤ i ≤ j ≤ 55, and exact divisibility of y by 2^(55−j).

If p passes the necessary root test, p ≡ 1 modulo 3072. This forces i = 1 and w ≡ 1 modulo 1536. Otherwise the lower bound k stays fixed, so h = k+1 and every remaining prime after this step is a root. Define

    M = 11 · 17⁶ · 19² · 53³ · 79
    a = M (y / 2^(55−j))
    b = 2^(j−i−(h−1)) x.

The child's normalized equation gives a w ≡ b p modulo 1536. Substituting for p gives the second possible condition

    (2^i b − a) w ≡ b  (mod 1536).

The proof represents this coefficient by a natural number. Each congruence has the form c w ≡ b. For w = v z, the lemma ald_bucket verifies the resulting residue of z whenever a proposed inverse of c v passes an explicit multiplication check. The two conditions restrict w to at most two residue classes when the corresponding coefficients are units.

## Which factors can go in a table

Let J be the available ordinary factors and B a fixed list of ordinary primes outside the five repeated bases. [Alder53Complete](Alder53Complete.lean) proves that every positive odd part w covered by the original generator can be written as v z. All factors of v come from J outside B. The factors of z come from B or the repeated bases. Both parts inherit the restriction on squares of ordinary factors. The proof also shows that no prime in B missing from J divides z.

## Numerical evidence

The [calculation](check.py) groups products by residue modulo 1536. A table with the first 23 ordinary catalogue primes and the five repeated bases has 17,414 entries through 2³⁵. The second uses six ordinary primes and the five repeated bases, with 13,728 entries through 2⁴⁴. Where h ≥ k+2 the calculation uses direct enumeration.

The [recorded run](independent.log) considers 107,275 products after the table selection and closes all trials within six steps. The calculation rejects 20,283 candidate occurrences by proper divisors and another 974 by the base-two Fermat test. Neither filter certifies primality. The finite tables, search evaluation and proof of full coverage still need Lean verification.

For an independent comparison, run `python3 -B check.py .. --cross-check` from this release among its pinned siblings. It compares the candidates surviving the interval and child congruences at every table call with direct generation. The unshortened search considers 5,707,070 products.

## Verification

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Ajuga53Complete` and its dependencies on `LEAN_PATH`. The calculation uses Thymus53, Tilia53, Trifolium53 and Myrtle53 in both modes.

The [kernel replay](kernel.log) checked 21 declarations including 16 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

