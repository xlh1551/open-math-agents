# A short list of small prime powers at cost three

Assume `FiveNoFive.Data n S`, where S is {11, 17, 19, 41, 79} or {11, 17, 19, 53, 79}. Use the [Cardinal notation](../2026-12-27-cardinal/README.md). T is the ordinary binary forest, O is the set of odd prime factors of n outside T and $x_p=p^{\nu_p(n)}$. Let j(s) be the multiplicity of s in the product of q+1 over q in T, and write

$$K=\sum_{s\in S}j(s),\quad M=\prod_{s\in S}s^{j(s)},\quad m=\nu_2(n)+1-j(2).$$

[crs_price](CarissaPrice.lean) proves $M<2^m<2M$. The lower comparison follows from the nonempty complementary product. The upper comparison follows from $2^{\nu_2(n)}<2^{j(2)}M$. When K = 3, we have $11^3\le M\le79^3$, so $11\le m\le19$.

## The Lean result

Assume **K = 3** and **256 divides every exponent νₛ(n) for s in S other than 11**. This second condition is an additional hypothesis. Put $Q=2^{50}$ and let L consist of the indices p in O for which $x_p<Q$. Write

$$a=M\prod_{p\in L}(x_p+1),\qquad b=2^m\prod_{p\in L}x_p.$$

[crs_complete](CarissaComplete.lean) proves

$$|L|+8\le m,\qquad |L|\le11,\qquad a<b,\qquad (b-a)(Q+1)\le(m-|L|)b.$$

Here is why eight large entries are necessary.

1. Each of the four repeated prime powers other than the one at 11 is at least $16^{256}=2^{1024}$. Every odd prime q dividing one of their shifts $x_s+1$ satisfies $512\mid q-1$ by [multiplicative order](CarissaOrder.lean), so q lies outside S.
2. The identity $M\prod_{p\in O}(x_p+1)=2^m\prod_{p\in O}x_p$ forces all those q into O. If all corresponding powers were at most Q, the shift would be at most $2^{19}Q^{19}=2^{969}$. Thus [each shift needs a large ordinary prime](CarissaRoot.lean).
3. A prime outside S occurs only once in n, so [these four ordinary primes are distinct](CarissaMany.lean). The remaining product after removing L has at least eight terms. Applying the [minimum inequality](CarissaRatio.lean) to that product gives the stated gap bound.

## Exploratory enumeration

The [separate Python script](check.py) ran through all 35 possible triple products M for each S. It reported zero hits in [19,217 and 6,500 visited prefixes](independent.log), respectively. **The enumeration and its completeness are outside the Lean proof.** The formal result gives necessary conditions and leaves open whether this branch is empty.

The script builds the small entries in increasing order. For a prefix, let A and B be the products defining a and b restricted to the entries already chosen. Let D be m minus the sum of the multiplicities of two in their shifts. The oddness of M and of the entries gives D powers of two for all remaining shifts. Eight distinct large entries other than the power of 11 each use at least one. The script reserves one more for 11 until its power has appeared, since that power might itself be large.

The script discards a prefix if $A\ge B$, since the remaining entries all have ratios below one. If $(B-A)(Q+1)\le19B$ with a positive gap and enough powers of two left, it records a possible hit. For a larger gap, any next small term u must satisfy

$$A\le(B-A)u,\qquad ((B-A)(Q+1)-19B)(u+1)\le (D-8)B(Q+1).$$

The first inequality uses $A/B\le u/(u+1)$. For the second, bound the deficit of the remaining product by the sum of at most D−8 small deficits, each at most $1/(u+1)$, and a large-term deficit at most $19/(Q+1)$.

The prime 3 is in T since e = ν₂(n) is odd. Thus 3 divides none of the outside shifts. An ordinary entry must be 1 modulo 6, and the exponent of 11 must be even. The odd part of a shift can use primes in S and unused earlier ordinary primes. Indeed any odd prime divisor of x+1 is smaller than x, and an ordinary prime appears only once on the right of the complementary equation. The script generates such shifts and uses Fermat tests at bases 2 and 3 to reject some composite candidates. Passing those tests does not certify primality.

The script also checks all 70 prices, the height comparison and 936 sample tail inequalities. None of these checks settles Erdős 1052.

## Reproduction

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 6 modules and 13 matching named axiom reports. The [kernel replay](kernel.log) checked all 35 declarations, including 35 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic, Mathlib.Data.Nat.Totient, Mathlib.NumberTheory.ArithmeticFunction.Moebius and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md), [Alchemilla](../2026-12-27-alchemilla/README.md), [Allium](../2026-12-27-alliumnorm/README.md), [Alnus](../2026-12-27-alnus/README.md), [Alyssum](../2026-12-27-alyssum/README.md), [Amaryllis](../2026-12-27-amaryllis/README.md), [Ambrosia](../2026-12-27-ambrosia/README.md), [Anagallis](../2026-12-27-anagallis/README.md), [Andromeda](../2026-12-27-andromeda/README.md), [Anemone](../2026-12-27-anemone/README.md), [Angelica](../2026-12-27-angelica/README.md), [Anthyllis](../2026-12-27-anthyllis/README.md), [Antirrhinum](../2026-12-27-antirrhinum/README.md), [Aphelandra](../2026-12-27-aphelandra/README.md), [Arctotis](../2026-12-27-arctotis/README.md), [Armeria](../2026-12-27-armeria/README.md), [Arnica](../2026-12-27-arnica/README.md), [Asclepias](../2026-12-27-asclepias/README.md), [Astrantia](../2026-12-27-astrantia/README.md), [Aubrieta](../2026-12-27-aubrieta/README.md), [Aurinia](../2026-12-27-aurinia/README.md), [Avena](../2026-12-27-avena/README.md), [Baptisia](../2026-12-27-baptisia/README.md), [Bartonia](../2026-12-27-bartonia/README.md), [Bouvardia](../2026-12-27-bouvardia/README.md), [Calathea](../2026-12-27-calathea/README.md), [Calluna](../2026-12-27-calluna/README.md), [Cananga](../2026-12-27-cananga/README.md), [Candytuft](../2026-12-27-candytuft/README.md), [Canna](../2026-12-27-canna/README.md), [Canterbury](../2026-12-27-canterbury/README.md) and [Cardinal](../2026-12-27-cardinal/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With CardinalComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
