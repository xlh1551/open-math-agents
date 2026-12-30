# At most 19 ordinary outside roots at index sixty

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. Here S = {11, 17, 19, 53, 79}. An ordinary outside prime q is a root if it divides s^νₛ(n) + 1 for at least one s in S.

[Ajuga53Complete](Ajuga53Complete.lean) lowers the [previous bound](../2026-12-28-adonis53/README.md) on the number of roots from 20 to **19**. The [cyclotomic inequality](../2026-12-28-acanthus53/README.md) then bounds the sum of the divisor counts of the odd parts of the five exponents by 19. Under the first three assumptions, a sum of at least 20 forces index at least 61. The case of index sixty remains open.

## Following the least remaining prime

Suppose there are at least 20 roots. [Yew53](../2026-12-28-yew53/README.md) places them above 2²⁴. The [small-prime search](../2026-12-28-ziziphus53/Ziziphus53Search.lean) reserves 20 slots at that threshold. For a selection Y of primes below 58,000 the fraction x/y is the product of q/(q+1) over Y, kept unreduced. The state tracks a lower bound L on the remaining primes, their remaining cost j, their actual number h and a lower bound k on the number of remaining roots. Initially L = 58,000 and k = 20.

[Agave53](../2026-12-28-agave53/README.md) proved that choosing the least remaining prime p preserves this state. Put t = p+1 and i = ν₂(t). Then 1 ≤ i ≤ j−h+1. The odd part of t has factors only in S or the list of available ordinary factors. Only members of S may repeat. The [Oxalis53 generator](../2026-12-28-oxalis53/Oxalis53Complete.lean) therefore reaches the actual shift t with its exact cost i.

The next fraction is xp/(yt). Decrease h by one and j by i. Decrease k by one, stopping at zero, only if p exceeds 2²⁴ and is 1 modulo 3072. This necessary test can count a nonroot as a possible root. The lower bound stays valid.

## Which states can be rejected

Write M = 11 · 17⁶ · 19² · 53³ · 79, r = 2⁶⁰ x/(M y), δ = 1 + 2⁻⁵⁰⁰ and z(q) = q/(q+1). The [congruence lemmas](Ajuga53Residue.lean) require k ≤ h and

    M y 2^(5+h) ≡ 2^60 x  (mod 3).

When h = k every remaining ordinary prime is a root. The five repeated prime powers and all remaining roots are then 1 modulo 3072. Dividing each shifted power by two gives a factor equal to 1 modulo 1536. The checker first confirms that 2^(55−j) divides y before testing

    M (y / 2^(55−j)) ≡ 2^(j−h) x  (mod 1536).

The [interval proof](Ajuga53Interval.lean) supplies a least remaining prime when h > 0 and r > δ. Strictness gives p > 1/(r−1). Also p ≥ L, and p > 2²⁴ if h = k. Set v = r z(2²⁴)^k. Bounding all remaining factors at p gives r z(p)^h ≤ δ. Charging k roots at the uniform threshold gives v z(p)^(h−k) ≤ δ. Since z(p)^c ≥ 1−c/(p+1), the inclusive bounds on t are

    t ≤ floor(h r/(r−δ))
    t ≤ floor((h−k) v/(v−δ))    when v > δ.

The [search](Ajuga53Search.lean) also checks p ≡ 1 modulo 6 and uses a list of 100 potential proper divisors. A positive divisibility test rejects p only when the divisor lies strictly between 1 and p. The [soundness proof](Ajuga53Sound.lean) follows a genuine state through every such test. Running out of steps or lacking the hypotheses for the interval makes the computation report failure. Four steps suffice. To keep the kernel replay within memory, the proof splits on the parity of floor(p/2772) for the first unselected prime p. The [even case](Ajuga53Even.lean) and the [odd case](Ajuga53Odd.lean) each check the full prefix search. Each then follows its assigned first primes through at most three further steps. Every possible first prime belongs to one of the two cases.

## Reproduction

The [independent calculation](check.py) rebuilds the small catalogue by sieving and trial division, verifies 2,397 rational lower bounds and visits 4,976 prefix states. There are 111 terminal selections and 229 choices of selection and remaining size. Of these, 118 fail modulo 3 and 51 fail the all-root test. Of the remaining 60, twelve have empty intervals. The calculation considers 113,202 products over all costs, of which 41,928 lie in range. Proper divisors reject 553 occurrences of 419 distinct candidates. Including the shared initial step, the two parts visit 61,997 and 61,998 products respectively. See the [log](independent.log).

The ordinary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with `Agave53Complete` and its dependencies on `LEAN_PATH`. The independent calculation uses the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 releases in either mode.

The [kernel replay](kernel.log) checked 55 declarations including 36 theorem declarations. It excluded only the compiler’s partial implementation of `ajuNode`. Every theorem and the logical definition were checked. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
