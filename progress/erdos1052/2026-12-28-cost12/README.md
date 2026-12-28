# The cost-12 search on support 53

**Conditional numerical evidence for Erdős 1052.** The primary price tests leave 309 assignments. The outside search finds no continuation for any of them under the rules below. To derive a new theorem one still needs to show in Lean that every candidate forest passes into this enumeration and to certify its finite decisions. The uniform lower bound on odd cost remains 12.

Run `bash verify.sh` from this directory with Python 3.10 or later, Bash, GNU coreutils, an LP64 GNU C++17 compiler and GMP with C++ headers. The script checks the file manifest, recomputes the record sets and compares four new runs with their row logs. Assertions must be enabled. No Lean build, other source directories or network access are required.

## What was tested

Use the notation of [Kerria53](../2026-12-28-kerria53/README.md). The support is S = (11,17,19,53,79), the exponent of 2 is at least 17 and the odd cost of the binary forest is 12. Write b = 1 for exponent 2 at 11 and b = 0 for the remaining branch where the exponent at 11 is divisible by 4.

For each nonnegative five-vector h of sum 12 put M = ∏ sᵢ^hᵢ, m = bit length of M, ρ = 2^(m+1)/(3M). Of 1,820 vectors per branch, 1,065 satisfy ρ < 1. Put a = 14001/14000, δ = 1 + 2^(-30), C = (31·61/(32·62))^b. Set μ(v) = ∏ (1 + tᵢ/10⁶)^vᵢ with t = (28,25,25,3,3). The binary factor y(p) is (p − c(p)/10⁶)/(p+1), with c(p) defaulting to 10⁶. The tables give outside weights w(p) in billionths. Only the listed discounted leaves matter in the outside product. In the low branch remove the seven listed omissions.

* [Coefficient checks](cost12-coefficients.py) test 168 tabulated coefficients, 801 prime shifts from 28 smooth multipliers below 2,000, 300 pairs below 1,000 and eight rank cutoffs. The constants in [the tables](cost12-tables.json) are inputs to these finite checks.
* [Primary enumeration](cost12-independent.py) rebuilds the outside graph below 14,000, checks its local price inequalities and enumerates the smooth binary shifts. Its exact fraction search compares the entire set of accepted triples (h,G,E) against the [saved assignments](cost12-primary14.json.gz). The primary search uses a different split order from the one that generated those records.
* G ranges over subsets of {7,31,127,8191}, omitting 31 in the low branch. E ranges over the paid keys selected by y(p) μ(v(p)) < 1, where v(p) counts S in p+1. In the low branch exclude shifts divisible by 11 except at 43 and 373. The residual g = h − ∑_{p∈E} v(p) must be nonnegative with g₁ = 0 in the low branch. Write D for the discounted outside leaves after omissions.

The two simultaneous tests are

    (1 − 1/805306368) ∏_{p∈G∪E∪{131071,524287}} y(p) ≤ ρ δ μ(g)
    a^(16+6b) (1 − 11/2^23) C ρ ∏_{p∈D∖(G∪E)} w(p)
        ≤ a^m (2/3) δ (1 + 1/11^(6−4b)) (1 + 1/17^8)^4.

The first comparison is pruned using all remaining price factors with their debit constraints relaxed. A second pruning test multiplies the two comparisons and uses the smaller of 1 and each remaining joint factor. Both are necessary tests for acceptance.

| Branch | Paid keys | Assignments | Distinct h | Minimal forbidden sets |
|---|---:|---:|---:|---:|
| Low | 29 | 165 | 11 | 66 |
| High | 36 | 144 | 11 | 56 |

## Outside search

For fixed b and h a smaller forbidden set G ∪ E permits more outside choices. [The input converter](cost12-input.py) checks containment for all rows and also supplies an uncompressed list. Grouping retains a bit for each compatible set and discards a prefix only when every bit is gone or a separate necessary condition fails.

[The search](cost12-adaptive.cpp) starts with budget m − 5 − 6b, target U = (M/2^m)(128/121)^b, and shift costs ν₂(p+1). For selected X write r = ∏_{p∈X} p/(p+1). It tests the outside ratio against (U, U(1 + 2^(-500))]. Below the cutoff it enumerates primes congruent to 1 modulo 6, outside S and outside the forbidden set, excluding 31 and 61 in the low branch. Ordinary prime factors of a selected shift must already be available, occur once and may be consumed only once. Support factors can repeat. The low branch permits a shift divisible by 11 only at 43 or 373.

Prefix ratios use upper and lower integer approximations at scale 2^62. A suffix minimum relaxes child and exclusion constraints, reserving slots above the cutoff using the initial denominator bounds. At a completed prefix compute z = r/U exactly. At each continuation let j be the remaining budget, D the reduced numerator of z and H the largest integer satisfying (70 + 16H) 2^k ≤ 16·1564160 for k from 15 down to 8. Use D·R^(j−k) ≤ 2^H to require k+1 entries at or above R when j > k. If j ≤ k and D ≤ 2^H, reject. The powers of two for R are capped at exponents 59 for the initial ranks and 120 in the continuation.

When the least remaining p is forced below R, put c = j − k − 1 and A = 1 + 2^(-500). The linearized bounds in Kerria53 give

    p > 1/(z−1)
    p+1 ≤ c z (R−k−1) / (z (R−k−1) − A R).

The search uses this upper bound only with a positive denominator. It generates possible shifts p+1 from powers of two, support factors and unused smaller children, then recurses with z·p/(p+1). Trial division can retain large composites. A fourth run weakens the filter for p > 100,000 to divisors through 127. Intervals outside the implemented range, missing cuts and work-limit stops count as failures.

| Cutoff and input | Rows | Prefix nodes | Complete prefixes tested | Interval calls | Product steps |
|---|---:|---:|---:|---:|---:|
| 58,000 grouped | 22 | 3,405,042 | 170,975 | 353,945 | 14,976,276 |
| 58,000 minimal | 122 | 9,016,584 | 509,229 | 948,370 | 30,654,560 |
| 65,536 all | 309 | 26,001,178 | 1,159,567 | 1,982,837 | 54,106,782 |
| 58,000 grouped, weaker filter | 22 | 3,405,042 | 170,975 | 930,288 | 83,704,902 |

All four runs have zero unresolved cases and zero stops. Each row log gives the row number, b, m, small graph size, reserved count, prefix nodes, completed prefixes, interval calls, product steps, unresolved cases and stops. The runs share a C++ implementation. Changing the cutoff, grouping and divisor filter tests sensitivity to those choices. The numerical results alone cannot exclude cost 12 in the original problem.
