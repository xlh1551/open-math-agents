# Outside prices for support 41

[The theorem hbw_complete](Hibiscus41Complete.lean) gives an inequality for the ordinary primes left after the [ten largest are removed](../2026-12-27-heather41/README.md). Under `FiveNoFive.Data n S` with $S=\{11,17,19,41,79\}$ and $\nu_2(n)\ge17$, take any selection $L$ satisfying `hthChosen n S 10 20 L`. The earlier selection theorem supplies such an $L$ when the binary odd cost is at most 13.

Let $W=$ `csmW n S false L`. Write $m$ for the remaining binary budget and $r$ for the ratio defined in the theorem. Put $\ell=36001/36000$, $U=$ `csmU false`, and let $D$ be the 28 discounted keys with weights $w$ in [Weights](Hibiscus41Weights.lean). Every finite set $E$ disjoint from $W$ satisfies

$$\ell^{15}\frac{524283}{524288}\,r\prod_{q\in D\setminus E}w(q)\le \ell^m U.$$

This lets a subsequent search remove discounts for keys known to be in the binary forest. The theorem by itself does not exclude either cost 12 or cost 13.

## Proof and checks

[Data](Hibiscus41Data.lean) groups 328 primes in 64 intervals of width 564. [Rows](Hibiscus41Rows.lean) tests the possible residues below 36,000 against a multiple formed from the listed primes and the six special bases. [Coverage](Hibiscus41Coverage.lean) proves by induction that every small prime in $W$ is on the list. In particular, 31 stays eligible.

[Price](Hibiscus41Price.lean) treats 81 rows of weight one, 28 discounts, 218 single-child bounds and one two-child bound. At 6277 both 43 and 73 are needed because neither suffices separately. [Complete](Hibiscus41Complete.lean) combines the local inequalities without counting any child twice, then applies the reserve bound.

The [Python check](check.py) independently reconstructs the primes by stripping factors of $q+1$, verifies the 723 excluded composites and recomputes the weights by rational arithmetic. It also tests 100 closed forests. The [Lean audit](audit.py) covers 45 named statements in six modules. The [kernel replay](kernel.log) checks 130 declarations including 101 theorem declarations with no omissions. The [conclusion](Hibiscus41Complete.audit.log) uses propext, Classical.choice and Quot.sound.

Run `bash verify.sh` alongside the pinned packages with Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. It rebuilds prerequisites by default. The local checks used a compact cache of earlier proofs. With Heather41Complete and its dependencies already on LEAN_PATH, run `PREBUILT=1 bash verify.sh` for just these six modules.
