# Starting values and the next small prime power at cost three

Let `FiveNoFive.Data n S` hold, with S = {11, 17, 19, t, 79} for t = 41 or 53. Use the notation of [Cardinal](../2026-12-27-cardinal/README.md). The ordinary binary forest is T, and O contains the odd prime factors of n outside T. Write $x_p=p^{\nu_p(n)}$. For j(s) the multiplicity of s in the product of q+1 over T, set

$$e=\nu_2(n),\quad K=\sum_{s\in S}j(s),\quad M=\prod_{s\in S}s^{j(s)},\quad m=e+1-j(2).$$

Assume **K = 3** throughout. We use two different extra hypotheses, stated separately below.

## The initial pair

Assume **e ≥ 17**. The [Aphelandra](../2026-12-27-aphelandra/README.md) descent supplies a prime z in S that divides r+1 for some r in T and is 2 modulo 3. Its charge j(z) is positive. [crl_price](CarlinaPrice.lean) proves that M = zuv with u and v also in S, allowing repetitions. This removes the four triple products formed entirely from 19 and 79. By [Carissa](../2026-12-27-carissa/README.md), $M<2^m<2M$.

[crl_start](CarlinaTable.lean) proves that the pair (M,m) belongs to an explicit list of 31 pairs for t = 41 or the corresponding list of 31 pairs for t = 53. These are necessary conditions. Membership alone does not imply realizability.

## Continuing a partial list

Assume **256 divides νₛ(n) for every s in S other than 11**. The next result does not need the separate lower bound on e. Put $Q=2^{50}$. Take any subset J of O with $x_p<Q$ for each p in J. For any v such that $2^v$ divides the product of $x_p+1$ over J, put

$$A=M\prod_{p\in J}(x_p+1),\qquad B=2^m\prod_{p\in J}x_p,\qquad d=m-v.$$

By [crl_many](CarlinaMany.lean) at least eight large entries remain even after removing the index 11. [The budget](CarlinaPrefix.lean) gives $d\ge8$ and even $d\ge9$ if 11 is still missing. The exact product on the complement has ratio A/B.

[crl_complete](CarlinaComplete.lean) proves $A<B$. If $(B-A)(Q+1)>19B$, there must be a smallest remaining entry $u=x_q<Q$, and it satisfies

$$A(u+1)\le Bu,\qquad ((B-A)(Q+1)-19B)(u+1)\le(d-8)B(Q+1).$$

[The estimate](CarlinaGap.lean) bounds the total deficit due to the large entries by $19/(Q+1)$ and the remaining small entries by $(d-8)/(u+1)$. It applies even when J was chosen out of order.

[The classification and divisibility lemmas](CarlinaSupport.lean) give two possibilities for u. It is a positive power of 121 from the index 11, or it is an ordinary prime congruent to 1 modulo 6. In either case

$$u+1\mid 2^m\Big(\prod_{s\in S}x_s\Big)\Big(\prod_{p\in J\setminus S}p\Big).$$

An ordinary prime divisor of u+1 is smaller than u, so it must already be among the chosen entries.

## Exploring the finite search

The [Python check](check.py) matches both Lean tables to the filtered triple products and tests the minimum inequalities on 5,040 sample tails. It then tries the [Carissa search](../2026-12-27-carissa/README.md) with **both** extra hypotheses. The [recorded counts](independent.log) include the initial pairs.

| Candidate test | Reuse earlier ordinary primes across shifts | t = 41 | t = 53 |
|---|---|---:|---:|
| Fermat at 2 and 3 | No | 5,298 | 856 |
| Fermat at 2 and 3 | Yes | 7,000 | 1,752 |
| Fermat at 2 | Yes | 7,327 | 1,752 |
| Trial division by primes from 5 to 113 | Yes | 22,844 | 3,562 |

Each run recorded zero prefixes with enough powers of two left and a positive gap satisfying $(B-A)(Q+1)\le19B$. Reuse allows more branches. The trial division test permits a candidate equal to the divisor. The tests only reject some composite candidates.

**The exhaustive search has not been certified in Lean.** The formal results cover the initial lists and the necessary conditions on the next entry. A proof of exclusion still needs a justified transition from the finite state of a search to an exhaustive list of children, and a checked evaluation on all starting pairs. Erdős 1052 remains open.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 14 matching named axiom reports. The [kernel replay](kernel.log) checked all 44 declarations, including 42 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md) and [Carissa](../2026-12-27-carissa/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CarissaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
