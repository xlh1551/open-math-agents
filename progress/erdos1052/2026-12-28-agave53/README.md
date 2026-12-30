# Choosing the least remaining prime at index sixty

[Adonis53](../2026-12-28-adonis53/README.md) proved that there are at most 20 ordinary outside roots under FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. This package proves a transition for searching the remaining primes under the same hypotheses. **The bound of 19 remains unproved.**

## Verified transition

In [Agave53Complete.lean](Agave53Complete.lean), ord53State records the selected set Y, the exact number h of ordinary primes left, a lower bound k on the number of roots left, the remaining cost j, and the list J of available factors. It also carries a lower bound L for unselected primes and a fraction x/y representing the product of q/(q+1) over Y.

The lemma ord53_initial constructs this state at a terminal selection of the small-prime search. Given a least remaining prime p and bounds lo ≤ p and p+1 ≤ top, ord53_step proves that every odd prime divisor of p+1 belongs to S or J. Write i for the exponent of 2 in p+1. The other h−1 primes need at least one unit of cost each, so 1 ≤ i ≤ j−h+1.

Selecting p reduces h by one and j by i. The fraction becomes xp/(y(p+1)). The next list contains p and removes ordinary factors already used in p+1. The lemma ord53_roots permits decreasing k by one, down to zero, whenever p exceeds 2²⁴ and is 1 modulo 3072. Every root satisfies this test. A false positive simply weakens the lower bound.

## Numerical exploration

The [separate calculation](check.py) reserves 20 roots and visits 4,976 states. Its 111 terminal selections give 229 choices of selection and remaining size. After initial cuts 48 enter the ordered search. The calculation generates 111,048 odd products in total and finds no surviving case. See the [recorded output](independent.log). A proof of the proposed bound still needs to derive the intervals, justify each rejection and certify that the search covers all cases.

## Verification

Use Lean 4.33.1 and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 with its dependencies on LEAN_PATH. Run bash verify.sh with the pinned sibling directories or PREBUILT=1 bash verify.sh with Adonis53Complete and its dependencies on LEAN_PATH. The calculation uses the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 releases in both modes.

The [kernel replay](kernel.log) checked 17 declarations including 15 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

