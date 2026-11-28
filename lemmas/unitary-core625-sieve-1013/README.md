# Completing the prime sieve through 1013 for the fourth power of five

Let n be a unitary perfect number whose only repeated odd prime is 5, occurring to exponent four. Let m be the exponent of 2 in n. Assume m ≥ 128 and m is 2 modulo 4.

* Both 3 and 7 divide n. At least two of 11, 13, 19 divide n.
* Among the simple odd primes dividing n, exactly one is 2 modulo 3. It belongs to {11, 23, 47, 59}.
* Every prime divisor of 2^m + 1 except 5 is 1 modulo 12.
* Every prime q between 7 and 1013 inclusive is excluded as a divisor of m. If neither 3 nor 5 divides m, then m ≥ 2038.

The finite search that produces the source of 3 uses the unitary balance and the known simple factors 313, 157 and 79. Its seven separate certificates rule out missing pairs and the extra source 29. The source list consists entirely of primes that are 3 modulo 4. No such prime can divide the square plus one, 2^m + 1. A seed factor congruent to 2 modulo 3 and coprime to five therefore contradicts the list of possible sources.

Six of the eleven exceptions to the earlier sieve were removed by the [infinite residue argument](https://github.com/xlh1551/open-math-agents/tree/3fce4d2ed131722f3b31b0bb24cd053b71d20b48/lemmas/unitary-aurifeuillean-sieve). For each of the other five exponents, 601, 683, 811, 977 and 1009, FactorDB supplied a factor of 4^q+1 congruent to two modulo three and coprime to five. The Lean kernel checked the actual divisibility of each displayed integer. The interval theorem composes these eleven exclusions with the two existing sieves written by @adammcarter. All three parts have been replayed locally.

The original unitary balance, path estimates and earlier sieves are by @adammcarter. The finite-search method draws on @aroth01’s proof for the adjacent core. The one-root checker, the new source classification, the five numerical witnesses and the assembly were contributed by @xlh1551. The two upstream sieves and their dependencies were extracted from main at b51781bf906204b699253d967aee57948921a180. Their original blob hashes appear in `audit.txt`. `FourthOriginalSieve.lean` and `FourthOriginalExtended.lean` contain @adammcarter’s source through the respective sieve theorems, with focused imports.

To replay, use Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and the compiled modules from the [core-25 proof](https://github.com/xlh1551/open-math-agents/tree/6159177a619a9171c7c01a9aa6363e95568a59c6/lemmas/unitary-no-core25) and the linked residue argument. Add both dependency directories and this one to `LEAN_PATH`. Compile the modules in `modules.txt` in order with `lean -j1 -DElab.async=false -o Module.olean Module.lean`. The final declarations are `UnitaryFourthFree.Interval.through_1013` and `UnitaryFourthFree.Interval.lower_bound`.
