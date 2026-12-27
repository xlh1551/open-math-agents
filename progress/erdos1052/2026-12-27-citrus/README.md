# Forest cost at least six for two five-prime supports

[cle_complete](CitrusComplete.lean) proves

$$\boxed{\quad\text{FiveNoFive.Data }n\,S,\qquad \nu_2(n)\ge17\quad\Longrightarrow\quad K\ge6.\quad}$$

Here $K$ counts the repeated odd primes in the shifts of the binary forest, **with multiplicity**. A prime can contribute more than once. The [previous lower bound](../2026-12-27-chive/README.md) was five. This package rules out equality. It leaves higher costs and Erdős problem 1052 open.

## Hypotheses and notation

Write $e=\nu_2(n)$. The assumption `FiveNoFive.Data` includes each of the following.

* $n$ is unitary perfect and $5\nmid n$.
* The odd primes whose squares divide $n$ form $S=\{11,17,19,t,79\}$ with $t=41$ or $t=53$.
* $e\equiv1\bmod6$. Odd primes occurring to exponent one are either 3 or congruent to 1 modulo 3. Each $s\in S$ congruent to 2 modulo 3 has even exponent.
* For every prime $d\mid e$ congruent to 2 modulo 3, some $s\in S$ congruent to 2 modulo 3 divides $2^d+1$.

An ordinary prime is an odd prime factor of $n$ outside $S$. Form $T$ by starting at the ordinary prime divisors of $2^e+1$ and following each $q$ to the ordinary prime divisors of $q+1$. Write

$$j_s=\nu_s\left(\prod_{q\in T}(q+1)\right),\qquad K=\sum_{s\in S}j_s,\qquad M=\prod_{s\in S}s^{j_s},\qquad m=e+1-j_2.$$

Suppose $K=5$. The [price inequalities](../2026-12-27-chervil/README.md) give $m=\lfloor\log_2 M\rfloor+1$ and $2^{m+1}<3M$. Let $a$ denote the condition $4\nmid\nu_{11}(n)$.

## One lower bound for both forests

[Chrysanthemum](../2026-12-27-chrysanthemum/README.md) proved a weighted product inequality by choosing the least ordinary child of each nonterminal. [Cineraria](../2026-12-27-cineraria/README.md) used the powers of two available outside $T$ to compare two disjoint forests. [Cistus](../2026-12-27-cistus/README.md) accounted for every terminal whose shift is a power of two.

For the remaining terminals, $q+1$ has all its prime factors in $\{2\}\cup S$ and at least one in $S$. Let $P^+$ and $W^+$ be these terminals in the binary and outside forests, respectively. In the notation of those three proofs, the necessary inequality is

$$D_a\left(\prod_{q\in P^+}Y_1(q)\right)\left(\prod_{q\in W^+}H(q)\right)\le\lambda^m U_a,\qquad \lambda=1251/1250.$$

Here $D_a$ is `cisBound a` and $U_a$ is `cinU a`. The key is that a prime cannot occur on both sides.

For $q+1\le8192$, [cit_cover](CitrusCoverage.lean) reconstructs $q+1$ from its prime factorization and [Caspia's power lists](../2026-12-27-caspia/CaspiaSmooth.lean). It proves membership in one of the two [explicit lists](CitrusLists.lean). For each listed candidate take $B(q)$ to be $\min(1,H(q))$ rounded down to millionths. The [integer checks](CitrusPaid.lean) prove $B(q)\le H(q)$. Above the cutoff $B(q)=1$ suffices by the weighted tail estimate.

| $t$ | Candidates | Product of $B$ over the list, rounded down to millionths |
|---|---:|---:|
| 41 | 24 | 0.906542 |
| 53 | 27 | 0.906375 |

All $B$ factors lie in $(0,1]$. Including unused candidates can only decrease the product. Disjointness and [cit_baseline](CitrusBase.lean) therefore give $\prod_{q\in P^+\cup W^+} B(q)\ge0.9063$.

## The extra factor for a binary terminal

Set $A(q)=\min(1,Y_1(q)/B(q))$. Then $B(q)A(q)\le Y_1(q)$. Group the binary terminals by each $s\in S$ dividing $q+1$. Within a group, the [table](CitrusPrices.lean) and [entry bounds](CitrusEntry.lean) give a factor $u_s$ for at most one distinguished prime and a factor $v_s\ge u_s$ for every other prime.

| $s$ | Distinguished $q$ | $10^6u_s$ | $10^6v_s$ |
|---|---:|---:|---:|
| 11 | 43 | 997603 | 998423 |
| 17 | 271 | 995767 | 997617 |
| 19 | 151 | 997256 | 997489 |
| 41 | 163 | 997596 | 999576 |
| 53 | 211 | 997479 | 999339 |
| 79 | 157 | 997941 | 998334 |

By [the group estimate](CitrusProduct.lean), the product for $s$ is at least $f_s(j_s)$, where $f_s(0)=1$ and $f_s(h+1)=u_s v_s^h$. This uses the bound on group size by $j_s$. If a terminal belongs to more than one group, repeating $A(q)\le1$ only weakens the lower bound. [The overlap proof](CitrusOverlap.lean) justifies this step. [clk_complete](CitrusJoint.lean) now gives

$$D_a\cdot0.9063\cdot\prod_{s\in S} f_s(j_s)\le \lambda^m U_a.$$

## Excluding cost five

[CitrusVectors](CitrusVectors.lean) covers every vector of five nonnegative integers summing to five. There are 126 vectors per support, each tested for both values of $a$. [cle_check](CitrusChecks.lean) rules out all 504 combinations by kernel reduction with exact arithmetic. [cle_exclude](CitrusComplete.lean) applies the check to the actual charges.

The [independent calculation](check.py) uses trial division to reconstruct the two lists. It checks the rounded entries and witnesses and enumerates unordered quintuples of labels. The table shows its [results](independent.log). The last column is the smallest difference between the left side divided by $\lambda^m$ and $U_a$, rounded down to nine decimal places.

| $t$ | $4\nmid\nu_{11}(n)$ | Fail $2^{m+1}<3M$ | Fail product test | Minimum difference |
|---|---|---:|---:|---:|
| 41 | No | 48 | 78 | 0.002243458 |
| 41 | Yes | 48 | 78 | 0.000911266 |
| 53 | No | 53 | 73 | 0.001553180 |
| 53 | Yes | 53 | 73 | 0.000216725 |

The closest case has labels $17,53,79,79,79$, so $M=444228139$ and $m=29$. Even the rounded constants give a strict contradiction.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 12 modules and 37 matching named axiom reports. The [kernel replay](kernel.log) checked all 117 declarations, including 94 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md) and [Cistus](../2026-12-27-cistus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CistusComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
