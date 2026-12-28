# A finite catalogue of outside primes below 58,000

For Erdős 1052 on S = {11,17,19,53,79}, assume `FiveNoFive.Data n S`, ν₂(n) ≥ 17 and binary odd cost exactly 12. The low branch is ν₁₁(n) = 2. [`myx_complete`](Myrtle53Complete.lean) associates a recorded group and an exclusion set to the actual candidate and proves that the [153-row catalogue](Myrtle53Data.lean) covers every prime of its outside forest below 58,000.

## Why the list suffices

Every recorded set contains 7. In the high branch it also contains 31, while the definition of the low outside forest already removes 31. These two primes cannot occur. The list retains 127 because excluding it in every group would lose possibilities.

For each remaining prime p, consider p+1. The prime 2 and the five support primes can each occur at most 15 times since 2^16 exceeds 58,000. Every other prime factor is a smaller outside prime and occurs at most once. [Strong induction](Myrtle53Coverage.lean) therefore shows that the shift divides

    (product of the listed primes) · (2 · 11 · 17 · 19 · 53 · 79)^15.

The [sieve](Myrtle53Sieve.lean) checks the residue class 1 modulo 6. Every value passing the divisibility test is listed, is one of 1, 7 and 31, or has a proper divisor among 35 recorded witnesses.

## Filtering by group

The [filter theorem](Myrtle53Complete.lean) allows the next proof to use a smaller sorted list. To discard a row one can show that every set in the group forbids the prime, that the low-branch rule at 11 excludes it, or that one of its required smaller children is absent. The theorem gives the correct cost and proves that each listed child is a smaller member of the outside forest. It preserves a single compatible exclusion set for the whole forest.

This proves coverage of the small primes. The possible subsets and larger primes still require exclusion. The uniform lower bound stays at 12.

## Verification

The binary forest uses @tctx’s reachability construction in Left to Solve PR #72340. The [generator](generate.py) recreates the data module. [Independent prime factorizations](check.py) recover all 153 rows, including 43 with no ordinary child, 87 with one and 23 with two. The check also verifies proper divisors for all 383 composite exceptions. No Lean proof depends on Python results.

The [audit](audit.py) checked 24 named theorems against the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The independent [kernel replay](kernel.log) checked 57 declarations including 45 theorem declarations with zero omissions.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Monarda53Complete` and its dependencies on `LEAN_PATH`. The local runs used verified compiled dependencies and repeated the new build and kernel replay from the unpacked archive.
