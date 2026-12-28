# Removing the largest outside primes on support 53

This step toward Erdős 1052 gives simultaneous bounds on the two parts of a candidate forest. It explains why the [cost-12 experiment](../2026-12-28-cost12/README.md) can reserve eleven large primes and how to account for the factors of 11. The table-specific estimates and the finite searches still require proof.

Assume `FiveNoFive.Data n S`, S = {11,17,19,53,79} and e = ν₂(n) ≥ 17. The binary forest T consists of ordinary primes reached from ordinary prime factors of 2^e + 1 by following the divisors of each shift p+1. This uses the reachability construction by @tctx in Left to Solve PR #72340. The anchor forest is T with 3 removed. For a set X let R(X) be the product of p/(p+1) over X. The charge at s is the sum of νₛ(p+1) over p in X. Assume the sum of the charges of T at the five support primes is at most 12.

Write b = 1 when ν₁₁(n) = 2 and b = 0 otherwise. The [previous results](../2026-12-28-kerria53/README.md) ensure 4 divides ν₁₁(n) in the latter case. The outside set O consists of the ordinary primes outside T, with 31 and 61 removed when b = 1.

## What Lean proves

1. [Closure and uniqueness](Lavender53Closed.lean). If p belongs to O, each prime divisor q of p+1 outside S and distinct from 2 also belongs to O, with q < p. Its square cannot divide p+1, and two different parents cannot use the same child. Every initial segment of O is closed under these children.
2. [A common selection](Lavender53Outside.lean). Choose the eleven largest ordinary primes outside T as L. Each is at least 2^23. With W = O ∖ L, m = e + 1 − charge(T,2) and v = charge(W,2), the theorem gives v + 16 + 6b ≤ m. For M = ∏_{s∈S} s^charge(T,s), put ρ = 2^(m+1)/(3M). The binary bound R(anchor) ≤ ρ (1 + 2^(-30)) holds together with the outside estimate below.
3. [Accounting for 11](Lavender53Eleven.lean). Take any catalogue V containing 43 and 373. Let F consist of its entries that are terminals of the anchor forest. Its charges are bounded by the corresponding charges of T. When b = 1 the charge at 11 is **equal** to that of T. The only possible contributing primes are 43 and 373, whose shifts are 44 and 374. Neither shift admits an ordinary child in the anchor forest.

In `lvd_complete` the same F is disjoint from O. For b = 1 the set J = {31,61,241,967,3343,4597,4663,5323,13903} is disjoint from the anchor forest and O. Set J = ∅ for b = 0. Given a ≥ 1 and weights in [0,1] on a finite set D, assume

    ∏_{q∈W∩D} w(q) ≤ a^v R(W).

Then with C = (31·61/(32·62))^b the theorem gives

    a^(16+6b) (1 − 11/2^23) C ρ ∏_{q∈D∖(J∪F)} w(q)
        ≤ a^m (2/3) (1 + 2^(-30)) (1 + 1/11^(6−4b)) (1 + 1/17^8)^4.

The hypothesis about the weights matters. The next step is to verify it for the 27 discounts at a = 14001/14000. No exclusion of cost 12 follows from this package alone.

## Verification

The [audit](audit.py) checks 24 named theorems. Their reports use only the standard Lean axioms or a subset. The [kernel replay](kernel.log) checked 36 declarations including 35 theorem declarations with zero omissions. [Small arithmetic checks](check.py) use exact fractions and trial division.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Use `bash verify.sh` with the pinned sibling directories to rebuild prerequisites, or `PREBUILT=1 bash verify.sh` with `Kerria53Gap` and its dependencies on `LEAN_PATH`. The local runs used a compact cache for earlier proofs and repeated the new build and kernel replay from the unpacked archive.
