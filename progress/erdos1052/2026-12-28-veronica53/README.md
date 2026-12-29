# A lower bound of 163 for the prime base

Let `D : FiveNoFive.Data n S` and write `e = padicValNat 2 n`. If a prime divisor of e is at least 31 and congruent to 1 modulo 6, the [finite exclusions](Veronica53Bases.lean) give `163 ≤ p` in `vrc_base_lower`.

If also `17 ≤ e`, the binary odd cost is 13, and `kdnM n S = 60`, [Verbena53](../2026-12-28-verbena53/README.md) supplies a prime power representation of e with those base conditions. The [combined theorem](Veronica53Complete.lean) `vrc_complete` gives

- e = p^k for a prime p ≥ 163 with p ≡ 1 modulo 6.
- k is 1, 2 or 3. If k = 3, then 13567 belongs to `lotChosen n S`.

## Finite exclusions

The prime indices from 31 through 157 that are congruent to 1 modulo 6 are 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151 and 157. The argument for 31 specializes `tul_small` from [Tulipa53](../2026-12-28-tulipa53/README.md). The other exclusions adapt `FiveNoFiveComplementIndices`, `FiveNoFiveIndices1`, `FiveNoFiveIndices2` and `FiveNoFiveSmallIndices`, with obstruction and complement lemmas from `FiveNoFiveObstruction` and `FiveNoFiveComplement`. Local Lucas certificates come from `FiveIndexPrimes64` and the `OddBinaryPrimeFacts` series. The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340.

For 97, 103 and 157 an explicit divisor of 2^p + 1 is 2 modulo 3. For 73 the ordinary successor chain is 1753 → 877 → 439 → 5. The other successor arguments use a divisor of an ordinary prime plus one that is odd, is 2 modulo 3, and is coprime to 11, 17, 41 and 53. At 67 this witness follows one ordinary successor step.

## Verification

The two modules contain 48 theorem reports. The [independent Python check](check.py) uses the standard library to verify the modular powers and complete factorizations of p − 1 for the 22 local Lucas certificates. It checks the divisibilities and residue conditions for the 14 exclusions and uses trial division on the candidates for the base below 163. It also checks that the Lean modules use the relevant witnesses and that the final statement preserves Verbena’s conditions on k. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with [Verbena53](../2026-12-28-verbena53/README.md) and its dependencies on `LEAN_PATH`. Run `python3 -B check.py` to reproduce the arithmetic check.

The [kernel replay](kernel.log) checked 175 declarations including 173 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
