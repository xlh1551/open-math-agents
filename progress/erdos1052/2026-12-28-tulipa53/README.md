# Excluding a factor of seven in the dyadic exponent at index 60

Assume `D : FiveNoFive.Data n S`, `17 ≤ padicValNat 2 n`, `oddCost S (sourceForest n S 2) = 13` and `kdnM n S = 60`. Write `e = padicValNat 2 n`. The [conclusion](Tulipa53Complete.lean) `tul_complete` gives three restrictions.

* Seven does not divide e.
* Every divisor of e other than one is at least 31 and congruent to one modulo six.
* Each member q of `clvForced ∪ lotChosen n S` has a unique parent r in the anchor forest, with q dividing r + 1. This covers eighteen mandatory ordinary primes and also 13567 if selected. Different children may have the same parent.

The [conditional bound](Tulipa53Seven.lean) `tul_raise` gives `61 ≤ kdnM n S` when seven divides e. The remaining exponents at index 60 and the case of cost thirteen are open.

## The root at 43

[Torilis53](../2026-12-28-torilis53/README.md) forces 43 into both possible selected sets. If seven divides e then 43 divides the binary seed since 2^7 + 1 = 3 × 43 and e is odd. An ordinary parent of 43 would supply the same factor twice.

The [root comparison](Tulipa53Price.lean) applies to any selected key without a parent. Deleting that key preserves closure and the terminal status of every other vertex. Deleting it from the selection at the same time leaves all nonselected charges unchanged. This allows the exact price 43/44 in place of the discounted price of 43. The [finite bound](Tulipa53Seven.lean) exceeds the allowable upper bound by more than 101 parts per million without 13567 and more than 30 with it.

The shifted-index argument used in Canterbury at 13 also excludes 19. At both d = 13 and d = 19 the quotient (2^d + 1)/3 is prime. The Arnica descent would force d = 5f + 2, impossible in either case. Five cannot divide e, which excludes 25.

For any ordinary seed divisor q, the order of −2 modulo q divides both e and q − 1. [Trigonella53](../2026-12-28-trigonella53/README.md) tested all eligible orders at least 13 for the fixed binary primes. The final module adds the test for 13567. Among the nineteen ordinary candidates the only possible order congruent to one modulo six is seven at 43. The new exclusion therefore forces an ordinary parent for every candidate that occurs in the selection or the fixed set. Ordinary supply gives uniqueness.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The package contains three modules with sixteen named theorem reports. The [independent calculation](check.py) checks the two price differences with rational arithmetic and recomputes all nineteen orders. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Trigonella53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Clover, Eyebright, Lilac53, Lotus53, Thymus53, Tilia53 and Trigonella53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 40 declarations including 38 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
