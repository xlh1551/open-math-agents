# The binary forest has cost at least ten

[Theorem crw_complete](CrownvetchComplete.lean) raises the [Cornflower bound](../2026-12-27-cornflower/README.md) from nine to ten for the two restricted supports in Erdős 1052.

Assume `FiveNoFive.Data n S` and $e=\nu_2(n)\ge17$. In particular, $n$ is unitary perfect, $5\nmid n$, and the repeated odd primes are $S=\{11,17,19,t,79\}$ with $t=41$ or $53$. See [Clover](../2026-12-27-clover/README.md) for the full restrictions. An ordinary prime is an odd prime divisor of $n$ outside $S$. The binary forest $T$ starts with the ordinary prime factors of $2^e+1$ and follows ordinary prime divisors of $q+1$ from each $q$. Then

$$K=\sum_{s\in S}h_s\ge10,\qquad h_s=\sum_{q\in T}\nu_s(q+1).$$

This counts prime factors with multiplicity. The result allows composite $e$. It leaves both supports open.

## Why the last cases need separate tests

By Cornflower it suffices to exclude $K=9$. Put $M=\prod_{s\in S}s^{h_s}$, $m=\lfloor\log_2 M\rfloor+1$ and $r=2^{m+1}/(3M)$. The [Cosmos estimates](../2026-12-27-cosmos/README.md) give $32\le m\le57$, $r<1$ and a narrow interval for the binary product on $P=T\setminus\{3\}$.

$$r\le\prod_{q\in P}\frac q{q+1}\le r(1+2^{-30}).$$

[Cotinus](../2026-12-27-cotinus/README.md) also bounds a joint product over the terminals of $P$ and a disjoint outside forest $W$. Write $Y(q)=Y_1(q)$ for the binary factor and $F(q)=F_\lambda(q)$ for the outside factor, with $\lambda=13000/12999$. The first joint test alone leaves 21 vectors. For those vectors the two sides of the interval constrain which terminals can occur in each forest.

## From terminals to prices

1. [Cotoneaster](CrownvetchCotoneaster.lean) separates free terminals, where $q+1$ is a power of two, from paid terminals, where some $s\in S$ divides $q+1$. The paid lists through $q+1\le32768$ contain 34 candidates at 41 and 37 at 53. For the free factors set
   $$f=\frac{49151}{49152}\prod_{q\in C}Y(q),\qquad C=\{7,31,127,8191\}.$$
   Omit 31 from $C$ when $4\nmid\alpha$ for $\alpha=\nu_{11}(n)$. The remaining exponents are odd and at least 17, with combined deficit at most $\sum_{j\ge0}2/2^{17+2j}=1/49152$. The binary free product is at least $f$. Either the joint free product is at least $(2001/2000)f$, or the outside free product is at least one.
2. [Cowslip](CrownvetchCowslip.lean) rounds $\min(1,F(q))$ down to billionths to obtain $B(q)$, using one beyond the cutoff. Put $A(q)=\min(1,Y(q)/B(q))$. The product of the candidate $B$ values, itself rounded down to billionths, gives a common lower bound $B_0$. Each paid terminal in $P$ contributes a further factor $A(q)$.
3. When $\alpha=2$, the shift at 43 consumes one copy of 11. At most one other ordinary shift can be divisible by 11, and its valuation at 11 is one. Price that terminal, if present, using the key 373. Both $Y$ and $B$ at 373 are lower bounds for the respective factors. Uniqueness prevents a collision with any actual 373. The candidate list for $B_0$ then retains only 43 and 373 among the shifts divisible by 11. The key 373 is charged a single 11, with no charge at 17.
4. [Crassula](CrownvetchCrassula.lean) and [Crocosmia](CrownvetchCrocosmia.lean) give ordinary keys up to three witnesses per label, bounded by $\nu_s(q+1)$. The codes $3q+j$ for $0\le j<3$ are distinct for a fixed label across keys and occurrences. The product of the witness prices is at most the required terminal value. The prices for each label are ordered from smallest to largest, with common later price $999938964/10^9$. Multiplying the first $h_s$ prices gives a lower bound even when fewer witnesses occur.

Write $C_0(h)$ for the resulting product over all labels using the full $A$ prices. Let $C_1(g),C_2(g)$ use the remaining $A,Y$ prices respectively once 37, 43 and 67 have been treated separately.

## Finite comparison

Use $d,D,U_j$ from [Cosmos](../2026-12-27-cosmos/README.md). In the following display $G(D)$ is the product of $q/(q+1)$ for the removed pair, or one if the pair is empty.

$$H=\lambda^d(1-5/2^{19})G(D)B_0,\qquad U=\lambda^m U_j.$$

Every feasible vector satisfies $HfC_0(h)\le U$. The version with an extra factor $2001/2000$ on the left fails for every vector with $r<1$. Thus the outside free product is at least one.

Let $E$ be the members of $\{37,43,67\}$ among the paid binary terminals. Subtract one charge at 19 for 37, at 11 for 43 and at 17 for 67 when present. The resulting vector $g$ must be nonnegative. With $A_E,B_E,Y_E$ denoting products over $E$, three more inequalities must all hold.

$$Hf A_E C_1(g)\le U,\qquad Hr\le UB_E,\qquad fY_E C_2(g)\le r(1+2^{-30}).$$

The first uses the remaining joint prices. The second uses the binary lower bound and disjointness, since the outside paid product can omit the factors of $E$ from the common baseline. The third uses the binary upper bound.

[Vectors](CrownvetchVectors.lean) transfers these conditions to the five coordinates of each charge vector. [Checks](CrownvetchChecks.lean) tests every vector of sum nine and every relevant subset of the three designated primes. [Complete](CrownvetchComplete.lean) derives the contradiction.

| Support | Case for $\alpha$ | Vectors | $r<1$ | After joint test | Nonnegative choices of $E$ | Survive |
|---|---|---:|---:|---:|---:|---:|
| 41 | Each of the three cases | 715 each | 423 each | 0 | 0 | 0 |
| 53 | $\alpha=2$ | 715 | 416 | 18 | 100 | 0 |
| 53 | $\alpha>2$ and $4\nmid\alpha$ | 715 | 416 | 0 | 0 | 0 |
| 53 | $4\mid\alpha$ | 715 | 416 | 3 | 16 | 0 |

## Verification

[check.py](check.py) independently enumerates the paid primes by trial division and evaluates 108 assignments of the small free candidates. It checks the four baselines and the surrogate comparisons, reconstructs all 60 price lists by integer powers, checks 348 terminal products and enumerates the nine-label multisets using exact fractions. For each of the 116 remaining choices, at least one inequality fails with a gap exceeding 70 millionths after division of the first two inequalities by $\lambda^d$ and the second also by $B_E$.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 7 modules and 78 matching named axiom reports. The [kernel replay](kernel.log) checked all 200 declarations, including 162 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md), [Cornflower](../2026-12-27-cornflower/README.md), [Cosmos](../2026-12-27-cosmos/README.md) and [Cotinus](../2026-12-27-cotinus/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CotinusComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
