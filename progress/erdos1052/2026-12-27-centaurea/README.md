# A forest ratio bound from five multiplicities

Let `FiveNoFive.Data n S` hold, where $S=\{11,17,19,t,79\}$ for $t=41$ or $53$. An ordinary prime is an odd prime divisor of $n$ outside $S$. Start $T$ with the ordinary prime factors of $2^{\nu_2(n)}+1$ and follow each $q$ to the ordinary factors of $q+1$. Write $P=T\setminus\{3\}$ and let $O$ be the odd prime divisors of $n$ outside $T$. Put

$$h_s=\nu_s\left(\prod_{q\in T}(q+1)\right),\qquad R(P)=\prod_{q\in P}\frac{q}{q+1}.$$

[ctr_complete](CentaureaComplete.lean) proves

$$\boxed{\quad F(O)\prod_{s\in S}L_s(h_s)\ \le\ R(P).\quad}$$

Here $F(O)$ is the [free leaf bound from Celosia](../2026-12-27-celosia/README.md). The only information about $O$ it uses is whether 7 and 31 belong to it. For each $s$, put $L_s(0)=1$ and $L_s(h+1)=a_sb_s^h$. These functions are nonincreasing. All five multiplicities may vary, and the bound holds at every cost $K=\sum_{s\in S}h_s$.

| $s$ | First possible $q$ | $a_s$ | $b_s$ |
|---|---:|---:|---:|
| 11 | 43 | $171/176$ | $174/176$ |
| 17 | 67 | $267/272$ | $270/272$ |
| 19 | 37 | $291/304$ | $150/152$ |
| 41 | 163 | $162/164$ | $162/164$ |
| 53 | 211 | $210/212$ | $210/212$ |
| 79 | 157 | $1251/1264$ | $630/632$ |

## One support prime at a time

A leaf of $P$ has no child in $P$. A paid leaf has at least one $s\in S$ dividing $q+1$. For fixed $s$, let $G_s$ be the set of all those leaves with $s\mid q+1$. Celosia assigns each leaf a weight $Y(q)=(q-c(q))/(q+1)$ with $1/4\le c(q)\le1$.

Write $q+1=ks$. Since $q\equiv1\pmod6$, primes $s\equiv1\pmod3$ allow $k=2$ or $k\ge8$. For $s\equiv2\pmod3$, the alternatives are $k=4$ or $k\ge16$. Indeed $k=10$ would give $5\mid q+1$ and hence $5\mid n$, contradicting the assumptions.

At most one leaf in $G_s$ can attain the first value of $k$. There $Y(q)=a_s$ by the [explicit table](CentaureaTable.lean). At every later value, [the lower bound](CentaureaEntry.lean) $Y(q)\ge1-2/(q+1)$ gives $Y(q)\ge b_s$. This also works when the first value is absent because $a_s\le b_s$.

Each leaf in $G_s$ contributes a factor $s$ to the product of shifts over $T$, giving $|G_s|\le h_s$. [Multiplying within a group](CentaureaProduct.lean) gives

$$L_s(h_s)\le L_s(|G_s|)\le\prod_{q\in G_s}Y(q).$$

## Why overlap is allowed

Every paid leaf appears in at least one group. A leaf in several groups contributes $Y(q)$ several times. Since $0\le Y(q)\le1$, the extra copies can only decrease the product. [Exchanging the products](CentaureaOverlap.lean) therefore gives

$$\prod_{s\in S}\prod_{q\in G_s}Y(q)\ \le\ \prod_{q\ \mathrm{paid}}Y(q).$$

Now multiply by $F(O)$ and apply [ced_complete](../2026-12-27-celosia/CelosiaComplete.lean).

In a partial search the membership of 7 or 31 in $O$ may be unknown. [ctr_selected](CentaureaComplete.lean) permits either omission independently when its membership has been established. Retaining the factor is always safe.

## Independent checks and scope

[check.py](check.py) computes the residue classes of $k$ through a full period modulo 30 and verifies the entries of the table using exact fractions. For each support it tests 2,048 sets drawn from small primes, including examples with overlapping groups and with more than one factor of a prime in a single shift. It also checks that applying $a_s$ on the first occurrence and $b_s$ on later occurrences agrees with the multiplicity formula on all 70 unordered quadruples per support. It compares all nine permitted combinations of known and actual omissions of 7 and 31. See the [recorded output](independent.log).

These examples test the arithmetic of the bound. The theorem applies generally under the stated hypotheses. It leaves the exclusion of $K=4$ and Erdős problem 1052 open.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 5 modules and 20 matching named axiom reports. The [kernel replay](kernel.log) checked all 76 declarations, including 65 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md) and [Celosia](../2026-12-27-celosia/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CelosiaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
