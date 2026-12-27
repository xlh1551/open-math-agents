# A lower bound of five for the forest cost

[chi_complete](ChiveComplete.lean) proves the following restricted result.

$$\boxed{\quad\text{FiveNoFive.Data }n\,S,\qquad \nu_2(n)\ge17\quad\Longrightarrow\quad K\ge5.\quad}$$

Here $S=\{11,17,19,t,79\}$ with $t=41$ or $53$. The hypotheses in `FiveNoFive.Data` require all of the following.

* $n$ is unitary perfect, $5\nmid n$, and $S$ is exactly the set of odd primes $p$ with $p^2\mid n$.
* $e=\nu_2(n)\equiv1\pmod 6$. Every odd prime occurring to exponent one in $n$ is either 3 or congruent to 1 modulo 3. Every $s\in S$ congruent to 2 modulo 3 has even exponent in $n$.
* For each prime $d\mid e$ congruent to 2 modulo 3, there is an $s\in S$ congruent to 2 modulo 3 with $s\mid 2^d+1$.

The proof allows composite $e$. Larger costs and Erdős problem 1052 remain open.

An ordinary prime is an odd prime factor of $n$ outside $S$. Let $T$ be the forest obtained from the ordinary prime factors of $2^e+1$ by following each $q$ to ordinary prime factors of $q+1$. For $j(s)=\nu_s(\prod_{q\in T}(q+1))$, put

$$K=\sum_{s\in S}j(s),\qquad M=\prod_{s\in S}s^{j(s)},\qquad m=e+1-j(2).$$

The bound is on the sum of multiplicities. A single prime can contribute several times. [Castor](../2026-12-27-castor/CastorComplete.lean) already gives $K\ge4$. We rule out equality.

## Starting the search

Let $O$ consist of the odd prime factors of $n$ outside $T$, and let $x_p=p^{\nu_p(n)}$. The [complementary equation](../2026-12-27-cardinal/README.md) is

$$M\prod_{p\in O}(x_p+1)=2^m\prod_{p\in O}x_p.$$

At $K=4$, [Chervil](../2026-12-27-chervil/README.md) gives $|O|\le m\le25$ and restricts $(M,m)$ to explicit tables. Choose three Boolean values as follows.

| Flag | Condition | Entries placed in the initial set $J$ |
|---|---|---|
| $g$ | $7\in O$ | 7 |
| $a$ | $4\nmid\nu_{11}(n)$ | 31, 61 and also 11 if $x_{11}<2^{50}$ |
| $b$ | $8\nmid\nu_{17}(n)$ | 157, 41761 and also 17 if $x_{17}<2^{50}$ |

Flag $b$ implies $g$. Flag $a$ implies $31\in O$, so $g,a$ specify the Chervil table. The [choices of powers](ChivePick.lean) at 11 and 17 range over $11^2,11^6,11^{10},11^{14}$ and $17^4,17^{12}$ respectively, with zero denoting omission. The [row lemma](ChiveRows.lean) verifies the product contributions and the powers of two in the shifts.

By [Chicory](../2026-12-27-chicory/README.md), $O\setminus J$ has at least $10-w$ large powers, where $w$ is twice the number of true flags among $a,b$ and the cutoff is $2^{50}$. Every remaining small entry equals an ordinary prime. Each remaining power exceeds $r$, initially 7 when $g$ holds and $b$ fails, and 30 otherwise.

## Why the search covers every solution

For the current list of selected indices $J$, set

$$A=M\prod_{p\in J}(x_p+1),\quad B=2^m\prod_{p\in J}x_p,\quad d=m-v+w,$$

where $v$ counts powers of two already accounted for in the selected shifts. A genuine solution requires $A<B$ and $d\ge10$. In particular the number of remaining small powers is at most $d-10$.

Set $Q=2^{50}+1$ and $G=(B-A)Q-26B$. At most 25 entries remain, so 26 is a valid upper bound. Each power of size at least $2^{50}$ contributes at most $1/Q$ to the upper bound on the deficit $1-A/B$. When $G>0$, [the gap estimate](ChiveGap.lean) forces a small entry. Its least value $q$ satisfies

$$q>r,\qquad A(q+1)\le Bq,\qquad G(q+1)\le(d-10)BQ.$$

The [prefix lemma](ChivePrefix.lean) also bounds the factors of $q+1$. Its odd part is a product of powers of primes in $S$ and a subset of previously selected ordinary primes. The [step lemma](ChiveStep.lean) shows that [Caspia's list generator](../2026-12-27-caspia/CaspiaSmooth.lean) includes the required shift. The recursive call adds $q$ and subtracts the dyadic payment for $q+1$.

[chi_sound](ChiveSound.lean) proves by induction that the checker can never return true on a genuine prefix. [The checker](ChiveTree.lean) returns false at depth zero and when the gap is inconclusive after the initial tests. Neither condition can certify an exclusion. [The initial prefix](ChiveStart.lean) satisfies the induction hypotheses, yet all [twelve table checks](ChiveChecks.lean) return successful exclusions by kernel reduction at depth 12. This contradiction rules out $K=4$.

## Independent arithmetic

[check.py](check.py) enumerates unordered prime quadruples, rebuilds the starting cases and uses exact fractions for the recursive bounds. It recomputes the ratio and the remaining powers of two at every prefix. It preserves duplicate shifts from the subset and support products. The [recorded counts](independent.log) describe this independent calculation.

| $t$ | Over budget initially | Starts searched | Prefixes | Generated shifts | Maximum depth | Unresolved |
|---|---:|---:|---:|---:|---:|---:|
| 41 | 68 | 298 | 1,360 | 22,544 | 8 | 0 |
| 53 | 58 | 341 | 1,325 | 10,321 | 9 | 0 |

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 10 modules and 33 matching named axiom reports. The [kernel replay](kernel.log) checked all 95 declarations, including 80 theorem declarations with no omitted proofs. The replay excluded one compiler-generated partial recursion helper, `FiveSeedForest.chiTree._unsafe_rec`. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md) and [Chicory](../2026-12-27-chicory/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With ChicoryComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
