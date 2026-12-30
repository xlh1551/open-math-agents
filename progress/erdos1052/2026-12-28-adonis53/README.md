# At most 20 ordinary outside roots at index sixty

Assume FiveNoFive.Data n S, ν₂(n) ≥ 17, binary odd cost 13 and kdnM n S = 60. The five repeated odd bases are S = {11,17,19,53,79}. An ordinary outside prime q is a root if it divides s^νₛ(n) + 1 for some s ∈ S. The [main result](Adonis53Complete.lean) sharpens the [Acer53 bound](../2026-12-28-acer53/README.md) from 21 to **20 roots**. By the [cyclotomic argument](../2026-12-28-acanthus53/README.md), the divisor counts of the odd parts of the five exponents also sum to at most 20. The case of index sixty remains open.

## Why one extra prime matters

If there are 21 roots, [Yew53](../2026-12-28-yew53/README.md) places them all above 2²⁴. Set aside 21 slots at that threshold. The [search](Adonis53Test.lean) over the small primes below 58,000 reaches 14 possible selections. For each selection write x for the product of its primes, y for the product of their successors and j for the remaining cost. Let h be the actual number of ordinary primes left, so 21 ≤ h ≤ j. Define

    M = 11 · 17⁶ · 19² · 53³ · 79
    r = 2⁶⁰ x / (M y)       z(t) = t/(t+1)       δ = 1 + 2⁻⁵⁰⁰.

The [balance equation](../2026-12-28-acer53/Acer53Balance.lean) modulo 3 excludes 15 pairs of a selection and a possible count h. The [ratio bound](Adonis53Price.lean) excludes another six by testing whether r z(58000)^(h−21) z(2²⁴)^21 exceeds δ. The only remaining counts are 21 and 22.

When h = 21, only roots and repeated bases remain outside the selection. Their powers are all 1 modulo 3072. Their shifted powers divided by two are therefore 1 modulo 1536. The [normalized equation](Adonis53Residue.lean) requires

    M (y / 2^(55−j)) ≡ 2^(j−21) x  (mod 1536).

The sole remaining pair with h = 21 fails this test. The kernel verifies the divisibility needed to divide y exactly.

## When h = 22

Now there is just one extra ordinary prime p besides the 21 roots. If a root divided another ordinary prime’s successor, it would occur twice in the shifted product. This contradicts squarefreeness. Also p can divide the successor of at most one root. Thus for at least twenty roots q, every prime dividing (q+1)/2 belongs to the five repeated bases or the [56 small candidates](../2026-12-28-ziziphus53/Ziziphus53Catalogue.lean).

Only the five bases can repeat in such a product. Up to 2²⁶ the [bounded enumeration](Adonis53Smooth.lean) from [Oxalis53](../2026-12-28-oxalis53/README.md) considers 3,523 products. The [independent calculation](check.py) finds five possible q in (2²⁴, 2²⁷] with q ≡ 1 modulo 3072. Each is composite.

| Candidate | Proper divisor |
|---:|---:|
| 42,823,681 | 499 |
| 44,224,513 | 641 |
| 95,001,601 | 1,709 |
| 111,605,761 | 151 |
| 132,962,305 | 5 |

Consequently [at least twenty roots exceed 2²⁷](Adonis53Support.lean). The extra prime must satisfy

    r z(p) > 1       and       r z(p) z(2²⁴) z(2²⁷)^20 ≤ δ.

One of the five remaining selections violates the second inequality already at 58,000. The other four require j = 22 and p < 2²². By the [cost bound](Adonis53Tail.lean), b = (p+1)/2 is odd. The same 61 primes suffice to factor b because the remaining roots cannot divide p+1 and p cannot divide its own successor. The normalized equation now requires

    M (y / 2³³) b ≡ x p  (mod 1536).

The [final case split](Adonis53Split.lean) rules out every b ≤ 2²¹ by this congruence and the two inequalities. This argument counts roots specifically. The previous bound of 22 for all ordinary outside primes at least 2²⁴ is unchanged.

## Verification

The ordinary forest uses @tctx’s reachability construction from Left to Solve PR #72340. The independent script reconstructs the catalogue by sieve and trial division, checks 2,397 rational bounds and visits 1,244 search states. It also permits arbitrary multiplicities in a separate calculation, which finds 3,647 products and one additional composite candidate. See the [output](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Acer53Complete` and its dependencies on `LEAN_PATH`. Both modes use the adjacent Thymus53, Tilia53, Trifolium53 and Myrtle53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 82 declarations including 69 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.

