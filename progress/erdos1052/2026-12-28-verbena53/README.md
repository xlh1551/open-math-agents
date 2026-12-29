# Bounding the power in the binary exponent

Let e be `padicValNat 2 n`. Under `FiveNoFive.Data n S`, e ≥ 17, binary odd cost 13 and `kdnM n S = 60`, the [conclusion](Verbena53Complete.lean) `vrb_complete` gives

    e = p^k,   p prime,   p ≥ 31,   p ≡ 1 mod 6,   1 ≤ k ≤ 3.

If k = 3, the optional key 13567 belongs to `lotChosen n S`. The argument leaves the prime, square and cube cases open.

[Valeriana53](../2026-12-28-valeriana53/README.md) assigns each nontrivial divisor of e a state (Z,X) of residual labels and selected keys. The states increase strictly in the product order along strict divisibility. For the prime power from [Vaccinium53](../2026-12-28-vaccinium53/README.md) this gives a chain of k states, one for each of p, p², …, p^k.

## Finite classification

For each global selection the [data module](Verbena53Data.lean) lists a small set of possible states. Twenty separate kernel checks cover all 81,920 assignments. Fixing the inclusion of 31 and 37, and also of 13567 when available, leaves 4096 subsets per check.

| Selected keys | Nonempty residual sets | Subsets checked | Candidates | Maximum chain length |
|---|---|---:|---:|---:|
| Fourteen mandatory | {17}, {53}, {17,53} | 49,152 | 11 | 2 |
| Mandatory plus 13567 | {17} | 32,768 | 13 | 3 |

For weight a/d and lower coefficient c, the inequality c d 2^j ≤ 1000000 a holds only up to a computable largest j if any j is possible. At that shift the upper inequality 1000000 a ≤ 1000011 d 2^j is easiest to satisfy. The [scan proof](Verbena53Sound.lean) shows that every state passing the interval test is listed. The [classification](Verbena53Classification.lean) verifies a rank increasing on every strict inclusion between listed states. Without 13567 every proper state has rank one. With 13567 the proper states have rank one for at most five keys and rank two otherwise. The full state has the largest rank in either case. By induction the i-th power has rank at least i.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The 24 modules contain 34 named theorem reports. The [independent calculation](check.py) recomputes the weights by rational arithmetic, compares the integer cutoff for every subset and derives the maximum chain lengths by dynamic programming. It finds ten two-state chains in the first table and five three-state chains in the second. These counts describe the finite tables. They do not establish that any such chain is realized by a solution. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Valeriana53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Thymus53, Tilia53, Eyebright, Lilac53, Lotus53, Vaccinium53 and Valeriana53 releases.

The [kernel replay](kernel.log) checked 80 declarations including 73 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
