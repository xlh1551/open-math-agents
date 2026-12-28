# A prime outside the selected keys forces an unused factor

Let `D : FiveNoFive.Data n S`, assume `17 ≤ padicValNat 2 n`, and write `T = sourceForest n S 2`. For every subset X of `lotChosen n S`, [teu_spare](Teucrium53Supplier.lean) gives a label z in S with z ≡ 2 modulo 3 such that

```lean
¬ z ^ (charge T z) ∣ shiftProduct X
```

This result holds independently of the cost. The earlier theorem `arn_complete` in `2026-12-27-arnica/ArnicaComplete.lean` supplies a prime r in T with z dividing r + 1. The [order and residue checks](Teucrium53Keys.lean) show that r lies outside the key list. Thus the complementary product contributes at least one factor of z. The subset X cannot use all available factors of z.

At binary odd cost thirteen, z is one of 11, 17 and 53. The [mask test](Teucrium53Mask.lean) checks the original selected mask. Among [Selago53](../2026-12-28-selago53/README.md) groups this rules out four low vectors and twelve high vectors. Before combining with other exclusions, 654 of 1,045 low masks and 738 of 1,313 high masks pass this test.

The [result](Teucrium53Complete.lean) gives positive charge at 17 if the exponent of 11 in n is two and charge at 79 at most six otherwise. It leaves cost thirteen open.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [audit](audit.py) checks 9 named theorems using at most `propext`, `Classical.choice` and `Quot.sound`. Independent [kernel replay](kernel.log) checked 19 declarations including 15 theorem declarations with no omissions.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Tanacetum53Complete`, `ArnicaComplete` and their dependencies on `LEAN_PATH`. The [independent calculation](check.py) uses pinned files in the adjacent `2026-12-28-selago53` and `2026-12-28-lotus53` directories in both modes. Local verification used compiled predecessors and repeated the new build and kernel replay from the extracted archive.
