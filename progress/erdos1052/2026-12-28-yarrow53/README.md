# A higher exponent at 11 and the possible outside roots

The theorem [yrr_eleven](Yarrow53Eleven.lean) applies to any FiveNoFive.Data n S. If 4 divides ν₁₁(n), then 4096 divides ν₁₁(n). There is no hypothesis on the binary cost, index or support choice in this implication.

The previous bound 2048 comes from Carnelian. The prime 1691123713 divides 11²⁰⁴⁸ + 1. If ν₁₁(n) were an odd multiple of 2048, this prime would divide the corresponding shift. It is larger than all support primes, so it would be an ordinary outside vertex. Its own shift is divisible by 23, a prime congruent to 2 modulo 3 outside either support. This contradicts the ordinary residue restriction.

## Outside parents

At e = padicValNat 2 n ≥ 17, binary odd cost 13 and kdnM n S = 60, [yrr_complete](Yarrow53Complete.lean) gives the following table. Call an ordinary prime q outside the binary side a root if it divides s raised to νₛ(n), plus one, for a repeated base s.

| Repeated base s | Divisor of νₛ(n) | Divisor of q−1 |
| --- | ---: | ---: |
| 11 | 4096 | 24576 |
| 17 | 512 | 3072 |
| 19 | 8192 | 49152 |
| 53 | 262144 | 1572864 |
| 79 | 4096 | 24576 |

The [order argument](Yarrow53Level.lean) works whenever νₛ(n) = 2ʲ u. The order of sᵘ modulo q is exactly 2ʲ⁺¹. Including q ≡ 1 modulo 3 gives the indicated [divisibility](Yarrow53Root.lean). In particular every outside root is one modulo 3072. If it is not one modulo 24576, its repeated supplier must be 17.

By the [outside balance](Yarrow53Parent.lean), every ordinary outside prime is a root or divides the shift of a strictly larger ordinary outside prime. In particular the largest such prime is a root. The index-sixty exclusion remains open.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [independent checker](check.py) checks primality by trial division, the predecessor certificate, the obstructed shift, the table and examples of the order argument. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Xylosma53Complete` and its dependencies on `LEAN_PATH`.

The [kernel replay](kernel.log) checked 23 declarations including 21 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
