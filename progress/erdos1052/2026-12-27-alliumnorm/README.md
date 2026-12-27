# Erdős 1052 · A fixed height saving on at least a constant times H/log H blocks

Fix any natural numbers $K,B,L,N$. There exist constants $C>0$ and $H_0$ such that for every integer $H\ge H_0$ we can choose a finite set $W\subseteq[B+L+1,H]$ satisfying

$$
H\le C\,|W|\,(\lfloor\log_2 H\rfloor+1).
$$

The intervals $[E-L,E]$, for $E\in W$, are pairwise disjoint. Each has $L+1$ positions. The [block theorem](AlliumNormAdditive.lean) gives the following guarantees.

* Each endpoint $E$ is 1 modulo 16, and $E\equiv1\pmod{4p}$ for all primes $p\le N$. Every prime divisor of $E$ exceeds $N$ and is 1 modulo 6.
* Every prime $h\equiv1\pmod4$ with $4h\le E+1$ satisfies $4h+K+L\le E$. These arithmetic guarantees and the count are unconditional.
* Write $e=\nu_2(n)$ and $h=\mathrm{bayHeight}(d)$. Assume **FiveNoFive.Data n S** and **CamelliaFree n S d**, the [five-prime case with zero odd cost](../2026-12-22/ember-next/camellia/README.md). For any $e\in[E-L,E]$, at every width, we get **$4h+K\le e$**.

The constants may depend on all four parameters. For each fixed $m$, this count eventually exceeds the earlier lower bound $H^{m/(m+1)}$. [Alchemilla](../2026-12-27-alchemilla/README.md) gives the larger saving $K\lfloor\log_2 e\rfloor$ on its own blocks. Getting the logarithmic saving at the new count remains open. The results do not imply a positive lower density, an actual qualifying witness, or a solution of Erdős 1052.

## Counting equal values

For $Q(U,V)=U^2+UV+V^2$ and any $S\subseteq[1,T]^2$ of integer pairs, [allm_image](AlliumNormImage.lean) proves

$$
|S|^2\le |Q(S)|\,49T^2(\lfloor\log_2 T\rfloor+1).
$$

The proof counts ordered pairs with equal $Q$. Apart from the diagonal we may orient them as $U>A$ and $V<B$. Write $U-A=kc$ and $B-V=kd$ with $c,d$ coprime. Put $X=U+A$ and $Y=V+B$. Equality gives $c(2X+Y)=d(X+2Y)$, so $2X+Y=d\ell$ and $X+2Y=c\ell$. The [four integers](AlliumNormCode.lean) $(c,d,k,\ell)$ determine the pair uniquely.

If $2^b\le\max(c,d)<2^{b+1}$, then $k\le T/2^b$ and $\ell\le6T/2^b$. This gives [at most $24T^2$ possibilities](AlliumNormShell.lean) per range and orientation. The two orientations and the diagonal give the [factor 49](AlliumNormPairs.lean). Cauchy–Schwarz converts the bound on ordered pairs to a lower bound on distinct values.

## Application to exponents

Choose a fixed period $8P$ divisible by 16 and by $4p$ for all primes below the required threshold. Put $U=8Pi$ and $V=8Pj+1$ for $1\le i,j\le J$. The [divisibility estimates](AlliumNormFixed.lean) leave at least half the square with coprime coordinates when $J\ge8P$. A [choice of side length](AlliumNormScale.lean) proportional to $\sqrt H$ keeps $Q\le H$. The [image estimate for subsets](AlliumNormValues.lean) works whenever a fixed fraction survives. Primitivity forces prime divisors of the norm to be 1 modulo 6 by the [order-three argument](../2026-12-27-agrostemma/AgrostemmaEligibility.lean).

For the height step take the small prime cutoff at least $K+L$. Write $A=(E-1)/4$. If the height bound fails, [ado_phase](../2026-12-27-adonis/AdonisHeight.lean) gives $h\equiv1\pmod4$ for these sufficiently large exponents. Then $A-h\ge3$ and is small. A prime factor of $A-h$ divides $A$ by the prescribed congruences, so it also divides the larger prime $h$, a contradiction.

## Verification

The [independent checks](check.py) enumerate all equal values on several squares, including 843,412 ordered pairs at $T=480$. They verify the coding and bounds, test 16 explicit endpoints by trial division, and check the cutoff inequalities in 40 cases. The [finite calculations](independent.log) test individual steps. Lean verifies the general proof.

Lean 4.33.1 passed the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log) with 8 modules and 31 matching named axiom reports. The [kernel replay](kernel.log) checked all 106 declarations, including 98 theorem declarations and no omissions. These totals include generated declarations. Earlier imports were prebuilt for replay.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH, including Mathlib.Data.Nat.Sqrt, Mathlib.Algebra.Order.BigOperators.Ring.Finset, Mathlib.FieldTheory.Finite.Basic and the imports of [AgeratumPrimes](../2026-12-27-ageratum/AgeratumPrimes.lean). Run `bash verify.sh` here to check the manifest, rerun the audits, build the imports from the adjacent [December 26 archives](../2026-12-26/README.md), [Adonis](../2026-12-27-adonis/README.md), [Ageratum](../2026-12-27-ageratum/README.md), [Agrostemma](../2026-12-27-agrostemma/README.md), [Ajuga](../2026-12-27-ajuga/README.md) and [Alchemilla](../2026-12-27-alchemilla/README.md), and compare the Lean reports and kernel log.

With SapDependency009 and its imports on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. With AlchemillaComplete and its imports already available, use `PREBUILT=1 bash verify.sh`.
