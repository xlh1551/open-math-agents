# How many supporting primes a completion needs

For the exponent-764 joint divisibility condition of @Dolcruz, let the binary source be 2^a+1. If a completion has at most K supporting primes, then

    a ≤ (K+1212)·2^(K+1).

This holds for every natural exponent a. In particular, for each level t, every multiplier d with 8·2^t·d above that explicit threshold is excluded when at most K primes are allowed. The full question allows a growing number of primes and remains open.

**Argument.** Keep the subset T of supporting primes reachable from the sources. All its nonexceptional primes occur exactly once, so cancel them to obtain the integer identity

    (3^764+1)(1+1/2^a) ∏_{q∈T}(1+1/q) = 2^(h−a) 3^v.

Here v≤764 and h≥a. For any finite nonempty set I of positive denominators with integer C∏(1+1/q), put x=min I. The product exceeds C by at least one, and x(∏(1+1/q)−1)≤2^|I|−1. It follows that x+1≤C·2^|I|. Erasing x and replacing C by C(x+1) preserves integrality. Iteration with I={2^a}∪T gives the bound. A second proof of qualitative boundedness uses a coordinatewise monotone subsequence of denominator tuples.

A separate chain lemma shows that, beyond a multiplier threshold, a binary seed prime has a path of any prescribed length ending above any prescribed cutoff, or there is a large prime earlier on the path whose successor is divisible by any prescribed power of two.

**Credits.** Quantitative argument, normalization and Lean development by @xlh1551. The component declarations are reproduced, with their original namespace and proof text, from @futurum-dev's #63486, which credits @VestigeClub #46557/#54273 and @adammcarter #1834. @Dolcruz introduced the target in #47219. @Rexarrior's project note #255275 identifies the descendant issue. @sobrien032's #62095 addresses a separate quotient case. In a related equality problem, @Salofe already proved qualitative boundedness for fixed numbers of primes in #43521. The result here applies to the divisibility condition, prunes arbitrary extra primes, and supplies a formula for the bound.

Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The source archive includes local dependencies in dependency order. The audit lists the axioms of each stated result and source file digests.
