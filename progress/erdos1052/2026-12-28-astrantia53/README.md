# Counting roots and their large children together

Assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and `oddCost S (sourceForest n S 2) = 13`. At index 60, the five bases are 11, 17, 19, 53 and 79. Let B sum the divisor counts of the odd parts of their exponents in n. Write E for the number of qualifying indices outside the five dyadic indices.

[The counting theorem](Astrantia53Complete.lean) gives **B + E ≤ 16** and **2B + E ≤ 30** for B ≥ 12 at index 60. In particular B = 13 permits only three qualifying extra indices. Without the condition B ≥ 12 we obtain B + min(5,E) ≤ 16. A larger sum forces the index to be at least 61. The index-60 case remains open.

## The shift bound

Each root q has at most 55 − B ordinary prime divisors of q+1. At most 22 − B of these are at least 2^24. Indeed, each of the B selected roots occupies a place in both counts, and no root divides another ordinary prime's successor. Suppose no support prime divides q+1 to the seventh power and every ordinary prime divisor is below 2^107. Each ordinary prime occurs once. The factor 2 occurs once, and the product of the five support primes is below 2^24.

[The refined estimate](Astrantia53Shift.lean) charges 24 bits per ordinary divisor and only 83 more for each in the upper tier. This gives

    q+1 ≤ 2^(1 + 6·24 + (55−B)·24 + (22−B)·83) = 2^(3291−107B).

For B ≥ 12 this is at most 2^2007. Each cyclotomic factor exceeds 2^2048. If its only odd prime divisor is q, squarefreeness bounds the factor by 2q, yielding a contradiction under the stated conditions on q+1.

## The union bound

Let R be the ordinary roots, and H the ordinary outside primes at least 2^107. Each chosen root lies in R ∩ H. Every qualifying index supplies either a second root or a child in H of its chosen root. A child is never a root. The [injection](Astrantia53Spare.lean) puts the children in H ∖ R, keeping the two types of extra primes disjoint. Thus B + 5 + E ≤ |R ∪ H|. Counting the selected roots in the intersection as well gives 2B + 5 + E ≤ |R| + |H| ≤ 35.

Every root exceeds 2^27 by Amaryllis53. The [new reserve](Astrantia53Reserve.lean) bounds all ordinary outside primes at or above 2^27 by 21. The [independent check](check.py) visits 248 catalogue states. The one remaining selection has budget 22 and fails modulo 3. There are no further ordered steps. It also verifies the arithmetic of the shift and the two counts. See the [log](independent.log).

## Verification

The binary forest uses @tctx’s reachability construction from Left to Solve PR #72340. Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling releases, or `PREBUILT=1 bash verify.sh` with Astilbe53Complete and its dependencies already built.

The [audit](audit.py) checks 13 named reports against the standard axioms propext, Classical.choice and Quot.sound. The [kernel replay](kernel.log) checked 24 declarations including 24 theorem declarations with zero omissions. A clean archive build reproduced all reports and the kernel replay.
