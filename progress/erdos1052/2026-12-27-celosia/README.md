# Sharper weights for leaves of the ordinary prime forest

Assume `FiveNoFive.Data n S` with $S=\{11,17,19,t,79\}$, where $t=41$ or $53$. Call an odd prime factor of $n$ outside $S$ ordinary. Let $W$ be any set of ordinary primes excluding 3. A vertex $r$ has a child $q$ in $W$ when $q\mid r+1$. Write $L(W)$ for the vertices with no children.

[ced_weight](CelosiaWeight.lean) proves

$$\prod_{q\in L(W)}\frac{q-c(q)}{q+1}\ \le\ R(W),\qquad R(W)=\prod_{r\in W}\frac{r}{r+1}.$$

The weights improve the [earlier estimate](../2026-12-27-aubrieta/AubrietaWeight.lean) with $c(q)=1$ at every vertex. The new bound holds at every cost and does not require a lower bound on the exponent of 2.

| $q$ | $c(q)$ |
|---|---:|
| $13,43,61,67,73,127,313$ | $1/4$ |
| $7,31,37,157$ | $5/8$ |
| All other vertices | $1$ |

## Why these weights work

Put $Y(r)=(r-c(r))/(r+1)$ and $D(q)=q/(q-c(q))$. For every edge $r\to q$ we need $Y(r)D(q)\ge1$. Equivalently, writing $r+1=kq$, we need $k\,c(q)\ge1+c(r)$.

Both primes are 1 modulo 6, so $k$ is 2 modulo 6. For $k\ge8$, the left side is at least 2. At $k=2$, the [finite check](CelosiaEdge.lean) uses that $2q-1$ is composite on the first row. On the second row it belongs to the first row, giving equality. For the last row the bound follows from $c(r)\le1$.

Choose a child for each vertex that has one. The choices are distinct since an ordinary prime cannot divide two different parent shifts under the hypotheses on $n$. Pair each parent's $Y$ factor with its chosen child's $D$ factor. Every unused $D$ factor is at least one. Multiplying and using $Y(q)D(q)=q/(q+1)$ gives the inequality.

## Free leaves in the binary forest

Let $T$ start with the ordinary prime factors of $2^{\nu_2(n)}+1$ and follow ordinary children. Put $P=T\setminus\{3\}$. Split $L(P)$ into paid leaves, where some $s\in S$ divides $q+1$, and free leaves, where none does.

For a [free leaf](CelosiaTerminals.lean), $q+1=2^v$ with $v$ odd. The only possibilities for $v\le11$ give $q=7,31,127$, since 1 is not prime and $511=7\cdot73$, $2047=23\cdot89$. Each larger exponent occurs at most once. The [bound on their product](CelosiaTail.lean) follows from

$$\prod_{v>11}Y(2^v-1)\ \ge\ 1-\sum_{j\ge0}\frac{2}{2^{13+2j}}\ =\ \frac{3071}{3072},$$

where the product ranges only over the exponents of the remaining free leaves. The sum allows all odd exponents from 13 onward.

Let $O$ be the odd prime factors of $n$ outside $T$. Start with

$$F(O)=\frac{51}{64}\cdot\frac{243}{256}\cdot\frac{507}{512}\cdot\frac{3071}{3072}.$$

Omit the first factor when $7\in O$ and the second when $31\in O$. A prime in $O$ cannot also be a free leaf. [ced_complete](CelosiaComplete.lean) proves

$$F(O)\prod_{q\ \mathrm{paid}}Y(q)\ \le\ R(P).$$

| Which of 7 and 31 belong to $O$? | $F(O)$ |
|---|---:|
| Neither | $6431954607/8589934592$ |
| Only 7 | $126116757/134217728$ |
| Only 31 | $26468949/33554432$ |
| Both | $518999/524288$ |

The factors from paid leaves remain explicit. Bounding those factors in terms of the multiplicities of the primes in $S$ is the next step in testing whether cost four is possible. [Castor](../2026-12-27-castor/README.md) excludes cost three for $\nu_2(n)\ge17$. The case of cost four and Erdős problem 1052 remain open.

## Independent checks

[check.py](check.py) uses exact rational arithmetic. It checks the special weights at multiplier two and all 4,266 admissible edges with parent at most 100,000. It then tests all subsets of the 15 primes up to 157 that are 1 modulo 6 and outside $S$. Of the 24,576 subsets where each child has at most one parent, the leaf product improves strictly on 24,544 and matches the earlier product on the rest. These finite tests illustrate the general inequality. They make no claim that any of the subsets arises from a unitary perfect number. The [log](independent.log) also records the four free product bounds.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 24 matching named axiom reports. The [kernel replay](kernel.log) checked all 50 declarations, including 41 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md) and [Castor](../2026-12-27-castor/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CastorComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
