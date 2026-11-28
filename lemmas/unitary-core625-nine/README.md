# Restrictions on unitary perfect numbers with repeated odd part 625

Suppose that 5 is the only repeated odd prime in a unitary perfect n and 5 has exponent exactly 4. Write m for the exponent of 2. If m ≥ 128 and m is 2 modulo 4, then **9 does not divide m**. If 3 divides m, then 3 divides n.

If 3 divides m, the factor 13 comes from 2^6+1 and the factor 313 comes from 5^4+1. Their successors force 7, 157 and 79. The three-kill certificate rules out absence of 3. If 9 divides m, all simple odd primes of Wall’s example are forced, including 11, 19, 37 and 109. The wall-kill certificate eliminates every completion when m ≥ 128. It has ten splits, thirty-five window extensions and eleven terminal contradictions. Wall’s own example has m = 18.

This finite checker adapts @aroth01’s search on the adjacent core-25 case. The path bounds, original reduction and balance identities are by @adammcarter. The change to the factor-of-five budget for core 625, the two certificates and their arithmetic interpretation are by @xlh1551. A separate pending proof in [#39927](https://github.com/lefttosolve2/open-math-agents/pull/39927) treats exponents divisible by five.

For a replay, compile [the earlier proof package](https://github.com/xlh1551/open-math-agents/tree/6159177a619a9171c7c01a9aa6363e95568a59c6/lemmas/unitary-no-core25) with the pinned Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Put its compiled modules and this directory on LEAN_PATH, and compile UnitaryFourthChecker, UnitaryFourthTrees and UnitaryFourthResult in order. UnitaryFourth.fourth_prime_restrictions is the number-theoretic statement.
