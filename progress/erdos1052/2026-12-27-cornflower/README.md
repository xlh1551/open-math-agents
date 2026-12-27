# Forest cost at least nine for two five-prime supports

[Theorem cfv_complete](CornflowerComplete.lean) proves

$$\boxed{\quad\text{FiveNoFive.Data }n\,S,\quad \nu_2(n)\ge17\quad\Longrightarrow\quad K\ge9.\quad}$$

[Comfrey](../2026-12-27-comfrey/README.md) proved $K\ge8$. We now exclude eight. The proof allows composite $\nu_2(n)$. It leaves higher costs and Erdős 1052 open.

## Hypotheses and notation

Write $e=\nu_2(n)$. The assumption `FiveNoFive.Data` includes each of the following.

* $n$ is unitary perfect and $5\nmid n$.
* The odd primes whose squares divide $n$ form $S=\{11,17,19,t,79\}$ with $t=41$ or $t=53$.
* $e\equiv1\bmod6$. Odd primes occurring to exponent one are either 3 or congruent to 1 modulo 3. Each $s\in S$ congruent to 2 modulo 3 has even exponent.
* For every prime $d\mid e$ congruent to 2 modulo 3, some $s\in S$ congruent to 2 modulo 3 divides $2^d+1$.

An ordinary prime is an odd prime factor of $n$ outside $S$. Form $T$ by starting at the ordinary prime divisors of $2^e+1$ and following each $q$ to the ordinary prime divisors of $q+1$. Write

$$j_s=\nu_s\left(\prod_{q\in T}(q+1)\right),\qquad K=\sum_{s\in S}j_s,\qquad M=\prod_{s\in S}s^{j_s},\qquad m=e+1-j_2.$$

Thus $K$ counts the primes of $S$ in the shifts $q+1$ **with multiplicity**. Suppose $K=8$. The [dyadic bounds](../2026-12-27-chervil/README.md) give

$$m=\lfloor\log_2 M\rfloor+1,\qquad 2^{m+1}<3M.$$

## A common lower bound for two disjoint forests

Let $a$ mean $\nu_{11}(n)=2$. Put $P=T\setminus\{3\}$ and let $W$ contain all ordinary primes outside $T$ below $2^{21}$, removing $31,61$ if $a$ holds. Write $L(V)$ for those $q\in V$ with no prime in $V$ dividing $q+1$. [Coneflower](../2026-12-27-coneflower/README.md) and [Coriander](../2026-12-27-coriander/README.md) give

$$\lambda^d\left(1-\frac{51}{2^{21}}\right)A\prod_{q\in L(P)}Y_1(q)\prod_{q\in L(W)}F_\lambda(q)\le\lambda^m U_j.$$

Here $\lambda=8192/8191$, $Y_l(q)=(q-c_l(q))/(q+1)$ and $F_l(q)=l^{\nu_2(q+1)}Y_l(q)$ use the [Coriander coefficients](../2026-12-27-coriander/CorianderTable.lean). Also $U_j=\frac23(1+2^{-17})(1+11^{-j})(1+17^{-4})^4$. The baseline $b$ below now depends on the support as well as the exponent at 11.

| $\nu_{11}(n)$ | $j$ | $d$ | $A$ | $b$ for $t=41$ | $b$ for $t=53$ |
|---|---:|---:|---:|---:|---:|
| 2 | 2 | 15 | $31\cdot61/(32\cdot62)$ | 0.892770 | 0.892123 |
| at least 4 | 4 | 9 | 1 | 0.888245 | 0.887601 |

**Power-of-two shifts.** If $q+1=2^v$, then $v$ is odd. [CornflowerFree](CornflowerFree.lean) shows that either $q\in\{7,31,127,8191\}$ or $v>13$, and that $F_\lambda(q)\ge Y_1(q)$ on this class. Each $q$ occurs at most once across the two forests. When $a$ holds, 31 is absent from both. For the tail, sum the deficits $1-Y_1(q)\le 2/2^v$ over odd $v\ge15$. The resulting [lower bound](CornflowerTail.lean) is

$$G_a=\frac{12287}{12288}\prod_{q\in E_a}Y_1(q),\qquad E_a=\{7,31,127,8191\}\setminus\bigl(\{31\}\text{ if }a\text{ else }\varnothing\bigr).$$

**Other shifts.** Their prime factors belong to $\{2\}\cup S$. Use the [Citrus lists](../2026-12-27-citrus/CitrusLists.lean) for $q+1\le8192$. Take $B(q)$ to be $\min(1,F_\lambda(q))$ rounded down to millionths on these candidates and one above the cutoff. [CornflowerPaid](CornflowerPaid.lean) checks the small entries with integer arithmetic. The large entries use the Coriander tail bound. When $a$ holds, [ConeflowerOutside](../2026-12-27-coneflower/ConeflowerOutside.lean) excludes 241 and 967. Since $0<B(q)\le1$, multiplying even the unused eligible factors gives a [lower bound](CornflowerBase.lean) of $b$ for the product of $B$ over both forests.

**Additional binary factors.** For $q\in L(P)$ with at least one label $s\in S$ dividing $q+1$, also take $R(q)=\min(1,Y_1(q)/B(q))$. For each label $s$, group all such terminals with $s\mid q+1$. The [table](CornflowerPrices.lean) lists exceptional terminal primes in order of increasing price. [CornflowerEntry](CornflowerEntry.lean) proves that each $R(q)$ is at least its assigned price. Use the last column for every unlisted terminal in that group. All prices are in millionths.

| $s$ | Exceptional primes $q$ | Corresponding prices | All others |
|---|---|---|---:|
| 11 | 43 | 999491 | 999493 |
| 17 | 271, 1087, 67 | 999148, 999258, 999276 | 999346 |
| 19 | 607 | 999241 | 999371 |
| 41 | 163 | 999355 | 999576 |
| 53 | 3391 | 999548 | 999577 |
| 79 | 157, 631 | 999327, 999591 | 999755 |

For example, the shifts $272$, $1088$ and $68$ are all divisible by 17. The price $0.999148$ applies only to $q=271$. If a group contains three distinct terminals with label 17, their product of $R$ factors is at least $0.999148\cdot0.999258\cdot0.999276$.

Each exceptional prime can occur at most once per group. [CornflowerTiers](CornflowerTiers.lean) proves a general product bound for an ordered list of exceptions. Let $f_s(h)$ be the product of the first $h$ prices, repeating the last column as needed. For a group of size $h$ the product of the $R(q)$ is at least $f_s(h)$. The induction removes the first exceptional prime if present. If it is absent, dropping its price can only increase the product of the first $h$ prices.

The [group size](CornflowerProduct.lean) is at most $j_s$, and $f_s$ is nonincreasing. [CornflowerOverlap](CornflowerOverlap.lean) allows a terminal to appear in more than one group since $R(q)\le1$. Combining the bounds in [cfz_complete](CornflowerJoint.lean) gives the necessary inequality

$$\lambda^d\left(1-\frac{51}{2^{21}}\right)A\,G_a\,b\prod_{s\in S}f_s(j_s)\le\lambda^m U_j.$$

## Checking cost eight

[cfv_expand](CornflowerVectors.lean) uses the [Comfrey enumeration](../2026-12-27-comfrey/ComfreyVectors.lean) to cover every vector of five nonnegative integers summing to eight. [cfv_check](CornflowerChecks.lean) rules out every row by kernel reduction with exact arithmetic. Counts below are **per value of** $a$.

| $t$ | Vectors | Fail $2^{m+1}<3M$ | Fail product bound after that filter |
|---|---:|---:|---:|
| 41 | 495 | 199 | 296 |
| 53 | 495 | 203 | 292 |

## Verification

[check.py](check.py) independently reconstructs the terminal candidates, verifies 22 rounded entries and six price schedules, then enumerates the multisets of eight labels. Of [1,980 rows](independent.log), 1,176 reach the product comparison. The smallest difference between the left side divided by $\lambda^m$ and $U_j$ exceeds $0.00001830$. It occurs at $t=53$, $\nu_{11}(n)=2$ and labels $(17,17,17,17,19,19,79,79)$, giving $M=188172896521$ and $m=38$.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 16 modules and 56 matching named axiom reports. The [kernel replay](kernel.log) checked all 161 declarations, including 126 theorem declarations with no omitted proofs. The replay excluded these compiler-generated partial recursion helpers, `FiveSeedForest.cftCost._unsafe_rec`, `FiveSeedForest.cftPrice._unsafe_rec`, `FiveSeedForest.cftGood._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md) and [Coriander](../2026-12-27-coriander/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CorianderComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
