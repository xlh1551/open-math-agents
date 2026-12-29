# A strictly increasing pair of sets for nested binary divisors

Assume `D : FiveNoFive.Data n S`, e = `padicValNat 2 n` ≥ 17, binary odd cost thirteen and `kdnM n S = 60`. [Vaccinium53](../2026-12-28-vaccinium53/README.md) proves e is a power of one prime. To study the possible powers, the [conclusion](Valeriana53Complete.lean) `val_complete` associates a pair of finite sets to each divisor t > 1 of e.

Write L for the globally selected keys and K(t) for the ordinary forest of (2^t + 1)/3. The state `valState n S t` has entries

* Z(t), the support labels with positive charge on K(t) ∖ L,
* X(t) = K(t) ∩ L, the selected keys belonging to K(t).

If t divides u and 3 ≤ t < u with u dividing e, the state increases strictly in the product order. Both sets are included in their counterparts for u and at least one inclusion is strict. The [level argument](Valeriana53Level.lean) uses the strict increase of the restricted odd cost from Arnica. Equal states would give equal charges at every support label. Every t > 1 dividing e is at least 31 here.

## Finite conditions on each state

The [charge bounds](Valeriana53Charges.lean) give at most one residual unit at each available label. The set Z(t) is nonempty because K(t) contains the restricted forest of a prime divisor of t. Define the weight w by

    w = 3 · (∏[s in Z(t)] s / llpRate(s))
          · ∏[q in X(t)] (aubOdd S {q} · llbY(q)).

The [interval argument](Valeriana53Interval.lean) extends the two prices from Urtica53 to arbitrary residual subsets. For some natural k the weight satisfies

    lower · 2^k ≤ 1000000 w ≤ 1000011 · 2^k.

| Globally selected keys L | Allowed residual labels | Lower coefficient |
|---|---|---:|
| Fourteen mandatory keys | 17 and 53 | 999919 |
| Same keys plus 13567 | 17 | 999848 |

A single row of this table applies to every divisor of the same e. The length of a strictly increasing chain of admissible states bounds the exponent of the prime in e. The theorem leaves the finite chain calculation open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The four modules include eighteen named theorem reports. The [independent calculation](check.py) checks both lower coefficients and the common upper bound by exact rational arithmetic. Across the two selections it verifies 131,072 support vectors and product identities, also including the empty residual assignment as a check of the formulas. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Vaccinium53Complete` and its dependencies on `LEAN_PATH`. Both modes need the adjacent Thymus53, Tilia53, Eyebright, Lilac53 and Lotus53 releases for the independent calculation.

The [kernel replay](kernel.log) checked 41 declarations including 30 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
