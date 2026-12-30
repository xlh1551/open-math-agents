# Two outside root obstructions at 17

Assume FiveNoFive.Data n S and e = padicValNat 2 n ≥ 17. The repeated exponent a = ν₁₇(n) is a multiple of 512 when 17 belongs to S. Neither 623617 nor 10383361 can divide 17ᵃ + 1.

On support 53 with 4 dividing ν₁₁(n), [Yarrow53](../2026-12-28-yarrow53/README.md) requires that an ordinary outside root supplied by a repeated base other than 17 must be one modulo 24576. Neither candidate is in that class. Consequently [yyw_complete](Yellowwood53Complete.lean) excludes both as outside roots, regardless of which repeated base supplies them. The theorem does not rule out either as an ordinary child.

## Short periods

Write a = 512k. For an odd d, divisibility of the shift by q forces bᵏ ≡ −1 modulo q where b ≡ 17^(512d) modulo q. The [period argument](Yellowwood53Period.lean) tests each residue of k modulo 2t. In both cases the only possible residue is t. Thus a is an odd multiple of 512t, and every divisor of 17 raised to 512t plus one must divide the actual shift.

| Candidate q | d | b | t | Forced divisor |
| ---: | ---: | ---: | ---: | ---: |
| 623617 | 21 | 590643 | 29 | 1841153 |
| 10383361 | 13 | 3924572 | 26 | 1198081 |

The [first divisor](Yellowwood53First.lean) is two modulo three and coprime to 2 and both possible supports. The [second divisor](Yellowwood53Second.lean) is prime and would be an ordinary outside vertex. Its own shift is divisible by 353, which gives the same residue obstruction.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) verifies both cycles and tests the first 5,000 multipliers for each candidate. It checks the second divisor by trial division and verifies both final obstructions. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Yarrow53Complete` and its dependencies on `LEAN_PATH`.

The [kernel replay](kernel.log) checked 20 declarations including 20 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
