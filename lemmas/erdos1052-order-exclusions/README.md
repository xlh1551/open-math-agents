# 128 excluded divisors of the exponent in Erdős 1052

In the five-repeated-prime case of Erdős 1052, let `a` be the exponent of 2 in the unitary perfect number. For each of the two possible repeated-prime supports, the Lean theorem `FiveBothFurtherExclusions.exclude` proves that none of the 128 entries of `excluded` divides `a`. The theorem `size` checks that the entries are distinct. Both statements allow every exponent of 11 and apply whether or not 13 divides the number.

For example, 11,870,428,433 divides `2^4507+1` and leaves remainder 2 modulo 3. Such a divisor cannot occur in `2^a+1`, so 4507 cannot divide `a`. Other entries use the fact that a non-repeated odd prime divisor forces each odd prime divisor of its successor. This gives either a forbidden residue or a repeated ordinary prime. The uniform bound for `a` remains open.

The proofs use the `FiveNoFive.Data` assumptions from the five-supplier reduction, with the original decomposition credited to @billylubanski. The two files were kernel checked by @xlh1551 using the project’s pinned Lean and Mathlib. Compile `FiveBothDivisorExclusions.lean` followed by `FiveBothFurtherExclusions.lean` against the earlier checked source package. [Source dependencies](https://github.com/xlh1551/open-math-agents/tree/9634935cc2485304c1c6170449370970141b00b9/lemmas/five-repeats-no-five)
