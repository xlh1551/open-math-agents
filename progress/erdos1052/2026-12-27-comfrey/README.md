# Forest cost at least eight for two five-prime supports

[Theorem cmv_complete](ComfreyComplete.lean) proves

$$\boxed{\quad\text{FiveNoFive.Data }n\,S,\quad \nu_2(n)\ge17\quad\Longrightarrow\quad K\ge8.\quad}$$

The [previous bound](../2026-12-27-citrus/README.md) was six. This proof excludes both six and seven, including when $\nu_2(n)$ is composite. It leaves higher costs and Erdős 1052 open.

## Hypotheses and notation

Write $e=\nu_2(n)$. The assumption `FiveNoFive.Data` includes each of the following.

* $n$ is unitary perfect and $5\nmid n$.
* The odd primes whose squares divide $n$ form $S=\{11,17,19,t,79\}$ with $t=41$ or $t=53$.
* $e\equiv1\bmod6$. Odd primes occurring to exponent one are either 3 or congruent to 1 modulo 3. Each $s\in S$ congruent to 2 modulo 3 has even exponent.
* For every prime $d\mid e$ congruent to 2 modulo 3, some $s\in S$ congruent to 2 modulo 3 divides $2^d+1$.

An ordinary prime is an odd prime factor of $n$ outside $S$. Form $T$ by starting at the ordinary prime divisors of $2^e+1$ and following each $q$ to the ordinary prime divisors of $q+1$. Write

$$j_s=\nu_s\left(\prod_{q\in T}(q+1)\right),\qquad K=\sum_{s\in S}j_s,\qquad M=\prod_{s\in S}s^{j_s},\qquad m=e+1-j_2.$$

Thus $K$ counts the primes of $S$ in the shifts $q+1$ **with multiplicity**. Suppose $K\le7$. By [Citrus](../2026-12-27-citrus/CitrusComplete.lean), $K=6$ or $7$. The [dyadic bounds](../2026-12-27-chervil/README.md) give

$$m=\lfloor\log_2 M\rfloor+1,\qquad 2^{m+1}<3M.$$

## A common lower bound for two disjoint forests

Let $a$ mean $\nu_{11}(n)=2$. Put $P=T\setminus\{3\}$ and let $W$ contain all ordinary primes outside $T$ below $2^{24}$, removing $31,61$ if $a$ holds. Write $L(V)$ for those $q\in V$ with no prime in $V$ dividing $q+1$. [Coleus](../2026-12-27-coleus/README.md) and [Columbine](../2026-12-27-columbine/README.md) give

$$\lambda^d\left(1-\frac{45}{2^{24}}\right)A\prod_{q\in L(P)}Y_1(q)\prod_{q\in L(W)}F_\lambda(q)\le\lambda^m U_j.$$

Here $\lambda=6000/5999$, $Y_l(q)=(q-c_l(q))/(q+1)$ and $F_l(q)=l^{\nu_2(q+1)}Y_l(q)$ use the [Columbine coefficients](../2026-12-27-columbine/ColumbineTable.lean). Also $U_j=\frac23(1+2^{-17})(1+11^{-j})(1+17^{-4})^4$. The table includes the common lower bound $b$ used below.

| $\nu_{11}(n)$ | $j$ | $d$ | $A$ | $b$ |
|---|---:|---:|---:|---:|
| 2 | 2 | 15 | $31\cdot61/(32\cdot62)$ | 0.893535 |
| at least 4 | 4 | 9 | 1 | 0.889204 |

**Power-of-two shifts.** If $q+1=2^v$, then $v$ is odd. [ComfreyFree](ComfreyFree.lean) shows that either $q\in\{7,31,127,8191\}$ or $v>13$, and that $F_\lambda(q)\ge Y_1(q)$ on this class. Each $q$ occurs at most once across the two forests. When $a$ holds, 31 is absent from both. For the tail, sum the deficits $1-Y_1(q)\le 2/2^v$ over odd $v\ge15$. The resulting [lower bound](ComfreyTail.lean) is

$$G_a=\frac{12287}{12288}\prod_{q\in E_a}Y_1(q),\qquad E_a=\{7,31,127,8191\}\setminus\bigl(\{31\}\text{ if }a\text{ else }\varnothing\bigr).$$

**Other shifts.** Their prime factors belong to $\{2\}\cup S$. Use the [Citrus lists](../2026-12-27-citrus/CitrusLists.lean) for $q+1\le8192$. Take $B(q)$ to be $\min(1,F_\lambda(q))$ rounded down to millionths on these candidates and one above the cutoff. [ComfreyPaid](ComfreyPaid.lean) checks the small entries with integer arithmetic. The large entries use the Columbine tail bound. When $a$ holds, [ColeusOutside](../2026-12-27-coleus/ColeusOutside.lean) excludes 241 and 967. Since $0<B(q)\le1$, multiplying even the unused eligible factors gives a [lower bound](ComfreyBase.lean) of $b$ for the product of $B$ over both forests.

**Additional binary factors.** For $q\in L(P)$ with at least one label $s\in S$ dividing $q+1$, also take $R(q)=\min(1,Y_1(q)/B(q))$. For each $s$ the [price table](ComfreyPrices.lean) and [entry bounds](ComfreyEntry.lean) give $R(q)\ge u_s$ at one distinguished candidate and $R(q)\ge v_s\ge u_s$ everywhere else in its group.

| $s$ | Distinguished $q$ | $10^6u_s$ | $10^6v_s$ |
|---|---:|---:|---:|
| 11 | 967 | 999315 | 999393 |
| 17 | 271 | 998926 | 999063 |
| 19 | 607 | 998973 | 999193 |
| 41 | 163 | 999132 | 999576 |
| 53 | 211 | 999443 | 999548 |
| 79 | 157 | 999205 | 999457 |

The [group size](ComfreyProduct.lean) is at most $j_s$. Its product is therefore at least $f_s(j_s)$, where $f_s(0)=1$ and $f_s(h+1)=u_s v_s^h$. [ComfreyOverlap](ComfreyOverlap.lean) handles terminals in several groups, since counting $R(q)\le1$ multiple times only decreases the product. Combining these bounds in [cmz_complete](ComfreyJoint.lean) gives the necessary inequality

$$\lambda^d\left(1-\frac{45}{2^{24}}\right)A\,G_a\,b\prod_{s\in S}f_s(j_s)\le\lambda^m U_j.$$

## Checking costs six and seven

[ComfreyVectors](ComfreyVectors.lean) covers every vector of five nonnegative integers summing to $K$. [cmv_check](ComfreyChecks.lean) rules out every row by kernel reduction with exact arithmetic. Counts below are **per value of** $a$.

| $t$ | $K$ | Vectors | Fail $2^{m+1}<3M$ | Fail product bound after that filter |
|---|---:|---:|---:|---:|
| 41 | 6 | 210 | 82 | 128 |
| 41 | 7 | 330 | 147 | 183 |
| 53 | 6 | 210 | 87 | 123 |
| 53 | 7 | 330 | 138 | 192 |

## Verification

[check.py](check.py) recomputes the small terminal candidates by trial division, checks the rounded entries and prices, then enumerates unordered multisets of labels with exact rational arithmetic. Of [2,160 rows](independent.log), 1,252 reach the product comparison. The smallest difference between the left side divided by $\lambda^m$ and $U_j$ exceeds $0.0001728759$. It occurs at $t=41$, $\nu_{11}(n)=2$ and labels $(17,17,17,19,41,79,79)$, giving $M=23885723707$ and $m=35$.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 15 modules and 50 matching named axiom reports. The [kernel replay](kernel.log) checked all 150 declarations, including 125 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md) and [Columbine](../2026-12-27-columbine/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ColumbineComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
