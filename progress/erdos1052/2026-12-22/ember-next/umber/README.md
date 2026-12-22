# Umber | Zero density of exceptional exponents across all widths

## Statement

Take the restricted five-prime case of Erdős 1052 with [FiveNoFive.Data and CamelliaFree](../camellia/README.md). Write e = v₂(n), j = ⌊log₂ d⌋+1, h = bayHeight d and s = ⌊log₂ e⌋. An exceptional pair (e,d) has a witness n,S satisfying these hypotheses with **4h+s > e+15**.

Let P(N) count distinct exceptional pairs with e ≤ N. [UmberPairs](UmberPairs.lean) proves, for every natural number N,

    ⌊log₂ N⌋ P(N) ≤ 160 N.

[UmberGlobal](UmberGlobal.lean) gives a single set E ⊆ {1,…,N} of exceptional exponents with the same bound. For **every** admissible n,S,d with e ≤ N and e outside E,

    4h + ⌊log₂ e⌋ ≤ e + 15.

There is no restriction on the width j. For each integer k ≥ 1 and every N ≥ 2^(160k), the proportion of exponents up to N that admit any exception is at most 1/k. Thus the exceptional set has natural density zero among all positive integers.

[Quill](../quill/README.md) gives a power saving within specific ranges of j. Its uniqueness theorem says each e admits at most one exceptional d, even across different witnesses. Thus the exponent and pair counts agree exactly. The definitions [poppyPairs](../poppy/PoppyPairs.lean) and poppyExponents take a = b = 0 here, so their width constraint is vacuous. The lemma `umber_mem_all` checks that equivalence explicitly.

This estimate allows infinitely many exceptions. It gives no relative density bound within the primes or within exponents represented by the original hypotheses. The general logarithmic estimate, the original cost bound and Erdős 1052 remain open.

## Counting integers with large prime factors

Fix b > 0 and D = 2^b. Call a positive integer rough if every prime factor exceeds D. The integer 1 is included. Write R(N) for the number of rough integers in [2,N].

**Prime count.** For any set of primes P in (D,M], [UmberPrime](UmberPrime.lean) gives b |P| ≤ 2M. Split at A = ⌈M/2⌉ and argue by strong induction on M. The primes above A divide the central binomial coefficient since they divide M! and neither denominator factorial. The product of these distinct primes is bounded by [the central coefficient](UmberChoose.lean), which is at most 2^(2⌊M/2⌋). This gives a contribution of at most 2⌊M/2⌋. The inductive contribution from primes at most A is at most 2A. The odd case uses Mathlib's `Nat.choose_middle_le_pow`.

**Divisor count.** If 1 ≤ y ≤ D^(j+1), then [at most 2^j divisors of y are rough](UmberDivisors.lean), whether or not y is itself rough. For j = 0 only 1 is possible. Otherwise take a prime p > D dividing y, if one exists, and put r = y/p. Each rough divisor either divides r or is p times a rough divisor of r. Since r ≤ D^j, the count at most doubles. When no such prime exists only 1 occurs.

**Double count.** Every rough nonunit ≤ N can be written zp with z rough and p a prime in (D,⌊N/z⌋]. For N ≤ D⁵, the [union bound](UmberCover.lean) and [interchange of sums](UmberMultiples.lean) give

    b R(N) ≤ 2 ∑_{rough z ≤ N} ⌊N/z⌋
           = 2 ∑_{1 ≤ y ≤ N} |{rough divisors of y}|
           ≤ 32 N.

This argument only uses finite sets, integer inequalities and divisibility.

## Applying Tansy

Let t = ⌊log₂ N⌋. If t < 160 use P(N) ≤ N. Otherwise put r = ⌊t/5⌋ ≥ 32 and b = r+1. Then N < D⁵ and D ≥ 256.

For an exceptional e ≤ N with a prime factor p ≤ D, [Tansy](../tansy/TansyCoefficient.lean) gives e < 128D⁴t. Thus these exponents are all in an interval of length M = 128D⁴t. [UmberGrowth](UmberGrowth.lean) proves

    128 · 16 · 25 · (r+1)³ ≤ 2^r

by induction from r = 32. Since t ≤ 5b, this implies btM ≤ 2^(5r) ≤ N. Every remaining exponent is rough and greater than 1. Consequently

    bt P(N) ≤ btM + bt R(N) ≤ (1+32t)N ≤ 160bN.

Cancel b to finish. The round constant 160 leaves room for improvements.

## Verification

The 12 core modules have 27 public theorem reports. [audit.py](audit.py) verifies the names and that each report uses at most propext, Classical.choice and Quot.sound. The saved fresh and original logs record the two replays against prebuilt upstream dependencies. [Independent checks](check.py) test 512 central binomial coefficients, 733,824 prefix cases for the counts and 9,841 logarithmic cutoffs. These tests play no role in the Lean proof.

For a full replay use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies built on `LEAN_PATH`. Set `TMPDIR` to scratch. Run `bash ember-next/umber/verify-all.sh` from the complete archive root. For the original route use `CAMELLIA_FULL_UPSTREAM=1` and original dependencies including the index classification modules needed by [Reed](../reed/README.md) and [Sedge](../sedge/README.md). Those optional originals are independent of Umber.
