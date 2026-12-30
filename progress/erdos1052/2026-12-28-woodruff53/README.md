# One exceptional root of the original binary quotient

Assume FiveNoFive.Data n S, e = padicValNat 2 n ≥ 17, oddCost S (sourceForest n S 2) = 13 and kdnM n S = 60. Write Q = (2ᵉ+1)/3. Call the prime divisors of Q its roots. By [Wisteria53](../2026-12-28-wisteria53/README.md), e is prime, at least 163 and congruent to 1 modulo 6.

The theorem [wdr_complete](Woodruff53Complete.lean) gives all of the following.

* Q is composite. Every root p exceeds 2e and satisfies e ∣ p−1.
* Exactly one root r is 3 modulo 8. All other roots are 1 modulo 24.
* For some z equal to 17 or 53, the shift r+1 is divisible by z exactly once. If 13567 is selected, z must be 17.
* Another root u differs from 1 modulo z.

These statements apply at the original e. They refine the earlier Arnica result about some descended prime exponent. The conditions remain necessary conditions only. Index sixty is still open.

## Proof

[The order calculation](Woodruff53Roots.lean) uses primality of e. Each root lies in the anchor forest outside the selected keys. The quadratic residue calculation from Aphelandra gives residue 1 or 3 modulo 8. Every root of residue 3 requires a [payment](Woodruff53Payment.lean) from a support label. The fourteen mandatory keys leave just one use each of 17 and 53. The optional key consumes the latter.

There is at least one exceptional root since Q is 3 modulo 8. [Two such roots](Woodruff53Unique.lean) would exhaust both labels. All others would be 1 modulo 8, making the squarefree product Q equal to 1 modulo 8.

Now take the label z paid by the exceptional root r. If every other root were 1 modulo z, then Q would be −1 modulo z, giving 2ᵉ ≡ −4 modulo z. A [calculation over the common period 104](Woodruff53Other.lean) rules this out for every odd e. Thus another root exists and differs from 1 modulo z. Its residues modulo 6 and 8 are both 1.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Five modules report eight theorems. The [independent checker](check.py) reconstructs the payments, enumerates payment patterns up to eight roots as examples, and computes the exact periods 8 and 52. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Wisteria53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Tilia53 package.

The [kernel replay](kernel.log) checked 22 declarations including 22 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
