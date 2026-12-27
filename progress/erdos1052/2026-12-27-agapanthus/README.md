# Erdős 1052 · One divisor list for a periodic family of intervals

A single list of 512 divisors proves the restricted bound **$4h+s\le e+15$ on $2^{6693}$ disjoint intervals of 1,025 integers each**. The proof works at every width and does not assume a factorization of the exponent.

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** from the [five-prime case with zero odd cost](../2026-12-22/ember-next/camellia/README.md). Let $e=\nu_2(n)$, $s=\lfloor\log_2 e\rfloor$ and $h=\mathrm{bayHeight}(d)$. With the explicit integers $H,P$ from the [table](AgapanthusTable.lean), define

$$
C(j)=4H+13+16Pj,\qquad I_j=[C(j)-1024,C(j)]\cap\mathbb N.
$$

The period $16P$ has 504 bits. The intervals are disjoint by [agp_separation](AgapanthusComplete.lean). All indices start at zero.

| Range | Conclusion under the hypotheses | Theorem |
|---|---|---|
| Any $j$, any $e\le C(j)$ | $4h+8205\le C(j)$ | [agp_all](AgapanthusComplete.lean) |
| $0\le j<2^{6693}$ and $e\in I_j$ | $4h+s\le e+15$ | [agp_wide](AgapanthusComplete.lean) |
| $0\le j<2^{520}$ and $e\in I_j$ | $4h+7s+20\le e$ and $4h+7181\le e$ | [agp_intervals](AgapanthusComplete.lean) |
| $E-85\le e\le E$ at the certified prime $E$ | $4h+8s\le e$ | [agp_prime_interval](AgapanthusComplete.lean) |

In every $I_j$ the first inequality implies $4h+7181\le e$. For $j<2^{6693}$ we have $C(j)<2^{7197}$, so $s\le7196$. This explains the exponent 6693 in the second row. The first $2^{520}$ intervals have $s\le1023$, giving the third row.

## Why the certificate repeats

The [Adonis argument](../2026-12-27-adonis/README.md) reduces a failed bound to a prime height in a descending list with step four. Put $U=H+4Pj$. For every $0\le i<512$, the entry at $i$ is a nontrivial proper divisor of $H-4i$ and divides $4P$. The [lifting lemma](AgapanthusCheck.lean) proves it remains a nontrivial proper divisor of $U-4i$ for every $j$. The 512 entries use 73 distinct primes.

[agp_ceiling and agp_periodic](AgapanthusHeight.lean) convert this exclusion into the first row. For $e$ far below the endpoint, the earlier bound $4h\le e+1$ suffices. For the remaining exponents the Adonis argument applies with a saving depending on the distance to the endpoint. The constant 8205 equals $16\cdot512+13$.

## A prime endpoint

The [residue restriction](../2026-12-27-adenium/README.md) requires every prime divisor of $e$ to be $1$ modulo $6$. [agp_link](AgapanthusComplete.lean) identifies one endpoint $E=C(j_*)$ with $j_*<2^{520}$. Lean proves that [this 1,016-bit integer](AgapanthusPrime.lean) is prime and $1$ modulo $6$. For $E=1+z2^{511}$, kernel reduction verifies $7^{z2^{510}}\equiv-1\pmod E$. The [order argument](AgapanthusOrder.lean), adapted from LotusPrime, forces every prime divisor to exceed $\sqrt E$ if $E$ were composite.

The interval count concerns integers. Existence of a witness satisfying the full assumptions remains unknown, even at the prime endpoint. The intervals are sparse and the logarithmic conclusion here has a finite index range. The general height bound, cost bound and Erdős 1052 remain open.

## Verification

Lean 4.33.1 matched seven modules and 24 named axiom reports across the [first build](replay.log), [fresh portable build](fresh.log) and [original-import build](original.log). The [kernel replay](kernel.log) checked 85 constants, including all 73 theorem declarations, in the new modules. It excluded one compiler-generated partial recursion helper. Earlier imports were prebuilt. The [independent Python check](check.py) reconstructs the list by the Chinese remainder theorem, matches the Lean numerals, checks the prime certificate and samples 57,442 endpoint cases. The universal claim follows from Lean. See the [check output](independent.log).

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on LEAN_PATH. From this folder run `bash verify.sh`. It uses the adjacent [December 26 archives](../2026-12-26/README.md) and [Adonis sources](../2026-12-27-adonis/README.md), checks the manifests and arithmetic, builds the imports and compares the proof reports and kernel log.

If SapDependency009 and its imports are already built and on LEAN_PATH, use `PREBUILT_GROUPS=1 bash verify.sh`. If AdonisHeight and its imports are also built and on LEAN_PATH, use `PREBUILT=1 bash verify.sh`.
