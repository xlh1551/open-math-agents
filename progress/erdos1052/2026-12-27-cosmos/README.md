# A comparison at cost nine using selected large primes

[CosmosComplete](CosmosComplete.lean) gives a necessary inequality for cost nine in the two remaining restricted cases of Erdős 1052. [Cornflower](../2026-12-27-cornflower/README.md) proved the lower bound $K\ge9$. Excluding equality is still open here.

## What changes at cost nine

For each of four or five repeated bases we select one large prime dividing its shift. We keep **all other large ordinary primes** in the outside forest, where they can contribute to the terminal estimates. This limits the loss from the selected primes to $5/2^{19}$.

Assume `FiveNoFive.Data n S` and $e=\nu_2(n)\ge17$. In particular, $n$ is unitary perfect, $5\nmid n$ and the repeated odd primes are $S=\{11,17,19,t,79\}$ with $t=41$ or $53$. See [Clover](../2026-12-27-clover/README.md) for the full restrictions. The argument allows composite $e$.

The binary forest $T$ starts at ordinary prime divisors of $2^e+1$ and follows ordinary prime divisors of each shift $q+1$. An ordinary prime is an odd prime divisor of $n$ outside $S$. Put $P=T\setminus\{3\}$ and let $O$ be the prime divisors of $n$ outside $\{2\}\cup T$. Define

$$h_s=\sum_{q\in T}\nu_s(q+1),\quad K=\sum_{s\in S}h_s,\quad M=\prod_{s\in S}s^{h_s},\quad m=e+1-\sum_{q\in T}\nu_2(q+1).$$

Suppose $K=9$. Then $11^9\le M\le79^9$ and $M<2^m<2M$, so $32\le m\le57$. For $G(V)=\prod_{q\in V}q/(q+1)$, [CosmosUpper](CosmosUpper.lean) bounds the binary ratio on both sides using [Chervil](../2026-12-27-chervil/README.md).

$$r\le G(P)\le r(1+2^{-30}),\qquad r=\frac{2^{m+1}}{3M}.$$

## Selected primes and the reserve

Write $\alpha=\nu_{11}(n)$. Use the following choices of repeated bases $H$, exceptional pair $D$, and exponents $j,d$.

| Condition | $H$ | $D$ | $j$ | $d$ |
|---|---|---|---:|---:|
| $\alpha=2$ | $S\setminus\{11\}$ | $\{31,61\}$ | 2 | 15 |
| $\alpha>2$ and $4\nmid\alpha$ | $S\setminus\{11\}$ | $\{31,61\}$ | 6 | 15 |
| $4\mid\alpha$ | $S$ | $\varnothing$ | 6 | 10 |

1. [CosmosRoot](CosmosRoot.lean) selects distinct $q_s\in O\setminus S$ with $q_s\ge Q=2^{19}$ dividing $s^{\nu_s(n)}+1$ for each $s\in H$. Indeed $|O|\le57$ and $|O\setminus S|\le52$. The repeated bases cannot divide these shifts. Small ordinary factors and the available powers of two together can supply at most $2^{57}Q^{52}=2^{1045}$, strictly below the shift. This uses $\nu_s(n)\ge256$ at $s\ne11$ and $\nu_{11}(n)\ge512$ when $4\mid\alpha$.
2. Let $L$ be the selected primes and $W=(O\setminus S)\setminus(L\cup D)$. [CosmosOutside](CosmosOutside.lean) proves closure under ordinary children other than 3. A selected prime cannot divide a second shift from an ordinary parent. When $4\nmid\alpha$, the chain through $61$ and $31$ accounts for both members of $D$.
3. [CosmosReserve](CosmosReserve.lean) proves $v+d\le m$, where $v=\sum_{q\in W}\nu_2(q+1)$. The five bases and $|L|$ selected primes use at least one power of two each. The pair, when present, uses six more since $32\cdot62=2^6\cdot31$.
4. [CosmosTail](CosmosTail.lean) gives $G(L)\ge 1-5/Q$. The ordinary primes in $O$ therefore contribute at least $(1-5/Q)G(D)G(W)$.

## Result

For any rational $\lambda\ge1$ and $z\le \lambda^v G(P)G(W)$, the [comparison](CosmosComplete.lean) is

$$\lambda^d(1-5/Q)G(D)z\le\lambda^m U_j,\qquad
 U_j=\frac23(1+2^{-30})(1+11^{-j})(1+17^{-8})^4.$$

Here $G(D)$ is $31\cdot61/(32\cdot62)$ or $1$. The upper bound uses the gains at the repeated bases and $e\ge31$ from the window for $m$.

## Verification

[check.py](check.py) verifies the height, tail and reserve constants, checks the weighted exponent inequality at $\lambda=13000/12999$ and enumerates all 715 cost-nine products per support. The necessary condition $r<1$ retains 423 products at $t=41$ and 416 at $t=53$.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 24 matching named axiom reports. The [kernel replay](kernel.log) checked all 46 declarations, including 38 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md), [Cardinal](../2026-12-27-cardinal/README.md), [Carissa](../2026-12-27-carissa/README.md), [Carlina](../2026-12-27-carlina/README.md), [Carnation](../2026-12-27-carnation/README.md), [Carnelian](../2026-12-27-carnelian/README.md), [Caspia](../2026-12-27-caspia/README.md), [Castanea](../2026-12-27-castanea/README.md), [Castor](../2026-12-27-castor/README.md), [Celosia](../2026-12-27-celosia/README.md), [Centaurea](../2026-12-27-centaurea/README.md), [Chervil](../2026-12-27-chervil/README.md), [Chicory](../2026-12-27-chicory/README.md), [Chive](../2026-12-27-chive/README.md), [Chrysanthemum](../2026-12-27-chrysanthemum/README.md), [Cineraria](../2026-12-27-cineraria/README.md), [Cistus](../2026-12-27-cistus/README.md), [Citrus](../2026-12-27-citrus/README.md), [Clover](../2026-12-27-clover/README.md), [Coleus](../2026-12-27-coleus/README.md), [Columbine](../2026-12-27-columbine/README.md), [Comfrey](../2026-12-27-comfrey/README.md), [Coneflower](../2026-12-27-coneflower/README.md), [Coriander](../2026-12-27-coriander/README.md) and [Cornflower](../2026-12-27-cornflower/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CornflowerComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
