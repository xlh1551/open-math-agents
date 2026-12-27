# Eleven forced primes for two five-prime supports

[Theorem clv_complete](CloverComplete.lean) shows that $256\mid\nu_s(n)$ for every $s\in S\setminus\{11\}$ under the hypotheses below. It also shows that every prime in the following set divides $n$.

$$\{7,13,31,37,43,61,67,73,103,127,157\}.$$

In particular, $13\mid n$ rules out [the exception at 17](../2026-12-27-chicory/ChicoryChain.lean). The [existing lifting argument](../2026-12-27-castanea/CastaneaSmall.lean) then gives $256\mid\nu_{17}(n)$.

The [previous result](../2026-12-27-citrus/README.md) showed that the binary forest has cost at least six. This proof works for every cost. It leaves both the upper bound on cost and Erdős 1052 open.

## Hypotheses

Assume `FiveNoFive.Data n S` and $e=\nu_2(n)\ge17$. In particular,

* $n$ is unitary perfect and $5\nmid n$.
* The repeated odd primes of $n$ are $S=\{11,17,19,t,79\}$ with $t=41$ or $53$.
* $e\equiv1\bmod 6$. Odd primes of exponent one are either 3 or congruent to 1 modulo 3. The primes in $S$ congruent to 2 modulo 3 have even exponent.
* For each prime $d\mid e$ congruent to 2 modulo 3, some $s\in S$ congruent to 2 modulo 3 divides $2^d+1$.

No primality assumption on $e$ is used.

## Bounding the whole forest

Let $U$ be the set of odd prime factors of $n$ outside $S$, with 3 removed. A closed subset $V\subseteq U$ contains all the prime factors in $U$ of $q+1$ whenever $q\in V$. Its terminals $L$ are those $q\in V$ for which $q+1$ has no such prime factor. Write

$$G(V)=\prod_{q\in V}\frac{q}{q+1},\qquad Y(q)=\frac{q-c(q)}{q+1},$$

where $c$ uses the first column of [Chrysanthemum](../2026-12-27-chrysanthemum/ChrysanthemumTable.lean) and defaults to one. The central [product bound](CloverFloor.lean) holds even if we include a set $Z'$ of missing small candidates in the product.

$$\frac{6619}{10000}\le\prod_{q\in Z'} Y(q)\prod_{q\in L}Y(q)\le\prod_{q\in Z'} Y(q)\,G(V).$$

Here $Z'$ is any subset of the candidate list for the given support that is disjoint from $L$. The second inequality is the rate-one weighted forest bound. The first follows from a finite sum over shifts as follows.

1. For any finite set $E$ of positive even integers supported on $\{2\}\cup S$, [CloverHarmonic](CloverHarmonic.lean) proves $\sum_{y\in E}1/y\le\prod_{s\in S}s/(s-1)$. Enlarge $E$ by taking all positive divisors of its elements, then remove multiples of the allowed primes in turn. Only 1 can survive. The factor from removing multiples of 2 cancels with the bound on the original even terms.
2. [CloverLedger](CloverLedger.lean) checks an auxiliary list of shifts disjoint from all terminal shifts $q+1>8192$. Each listed $y$ is even, divides a fixed common denominator $B$, and either is at most 8192, has the wrong residue modulo six, or has a certified composite predecessor. The strictly increasing order prevents duplicate charges. Summing the integers $B/y$ gives the exact numerator for the reciprocal sum.
3. Apply the harmonic inequality to the union of the auxiliary list and the large terminal shifts. Subtracting the auxiliary sum gives the [upper bound](CloverTail.lean) $R$ on the remaining reciprocal sum. Since $Y(q)\ge1-2/(q+1)$, the corresponding product is at least $1-2R$.
4. The small list consists of [Citrus candidates](../2026-12-27-citrus/CitrusLists.lean) and $7,31,127,8191$. Let $P$ be its full product of $Y$. All these factors lie in $(0,1]$, so taking any subset gives at least $P$. The displayed rational bounds give $P(1-2R)>6619/10000$ for either support.

| $t$ | Auxiliary shifts | Composite witnesses | Small candidates | Lower bound for $P$ | Upper bound for $R$ |
|---|---:|---:|---:|---:|---:|
| [41](CloverFortyOne.lean) | 327 | 97 | 28 | 0.66474 | 0.00147 |
| [53](CloverFiftyThree.lean) | 317 | 93 | 31 | 0.66379 | 0.00142 |

## Forcing the vertices

Write $\alpha=\nu_{11}(n)$, which is positive and even. The [upper bound](CloverUpper.lean) uses $a=2$ if $\alpha=2$ and $a=4$ otherwise.

$$G(U)\le U_a=\frac23(1+2^{-17})(1+11^{-a})(1+17^{-4})^4.$$

If one of $7,31,37,43,67$ were absent from the terminals in $U$, we could put it into $Z'$ and get $6619/10000\le Y(q)U_2$. Each of these five inequalities fails.

For $\alpha\ge4$ retain $V=U$ and set $B_4=6619/10000$. For $\alpha=2$, the forced term $43+1$ already uses one factor of 11, so neither $241+1$ nor $967+1$ can occur. The chain from $11^2+1$ forces 61 and 31. [Removing this pair](CloverSplit.lean) preserves closure, with $V=U\setminus\{31,61\}$. We may now take $Z'=\{31,241,967\}$, giving the [stronger bound](CloverBound.lean)

$$G(U)\ge B_2=\frac{6619}{10000}\frac{31\cdot61}{32\cdot62}\frac{1}{Y(31)Y(241)Y(967)}>0.667280895.$$

For both cases, $B_a>Y(q)U_a$ for $q=127,157$. They too must be terminals of $V$.

### Which parents must occur?

The forest argument pairs each nonterminal $p$ with its least child $q$, where $p+1=qk$. If the proposed parent $r$ is missing, the [multiplier tests](CloverTests.lean) force $k\ge k_0$ for any such pair with that child. They use the residue of $k$, the least-child property, primality of $p$ and the fact that an ordinary prime cannot divide a shift twice.

| Child $q$ | Missing parent $r$ | $k_0$ |
|---:|---:|---:|
| 7 | 13 | 8 |
| 31 | 61 | 8 |
| 37 | 73 | 32 |
| 13 | 103 | 44 |

The [modified weight](CloverWeight.lean) replaces the factor $q/(q-c(q))$ by $q/(q-2/k_0)$ at that child. The pairing inequality still holds since $Y(p)\ge1-2/(kq)$. After cancellation the lower bound for $G(U)$ improves to

$$B_a\frac{q-2/k_0}{q-c(q)}>U_a.$$

Thus each proposed parent must occur when the child belongs to $V$. Apply the first row before the last. In the case $\alpha=2$, the removed 61 was already forced. The smallest gap occurs for the omission of 103 when $\alpha=2$ and exceeds $48/10^6$.

## Verification

[check.py](check.py) reconstructs the rate-one coefficients from their keys, enumerates smooth shifts by prime powers, verifies the two lists and their witnesses, and checks the product and parent comparisons with exact rational arithmetic. Its [output](independent.log) also checks the five divisibilities used to lift the exponent of 17.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 13 modules and 50 matching named axiom reports. The [kernel replay](kernel.log) checked all 141 declarations, including 120 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md) and [Citrus](../2026-12-27-citrus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CitrusComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
