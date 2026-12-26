# Erdős 1052 · A stronger bound in the (2,3) residue class

[The new width theorem](UmbellulariaBound.lean) raises the required distance of $\beta$ from 1 by a factor of **256** when $t\equiv2$ and $e\equiv3$ modulo 4. The previous lower exponent was $t-1$. The new one is $t-9$. For example, when $\delta=46$ and $e\equiv3\pmod4$, the lower bound increases from $1+2^{-25}$ to $1+2^{-17}$.

## Statement

Assume the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and take $h$ to be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Set

$$
\delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad \beta=(2^j-d)/2^{j-h}.
$$

Then $\delta\ge44$. For $(t\bmod4,e\bmod4)=(2,3)$,

$$
1+2^{-(t-9)}\le\beta<2-2^{-\lfloor t/2\rfloor}.
$$

All other cases retain [Saponaria's bounds](../2026-12-26/README.md). Gap 44 has $t=25$ and is unaffected. The general height estimate and Erdős 1052 remain open.

## Why the first exclusion is finite

Write $p_i=\lfloor2^i\beta\rfloor$. Assume $p_{t-2}=2^{t-2}$. By [Tradescantia](../2026-12-26/tradescantia/README.md), $p_{t-1}=2^{t-1}+1$, $143\mid d-1$ and, for $t\ge120$, $61\mid d-1$. In the upper failure record, $m\ge2t-4$. Let $n_i$ denote the high $i$ bits of $q-1$ on the record's $m$-bit scale.

- The [prefix identity](UmbellulariaResidues.lean) links $p_{t-1+i}=2^{t-1+i}+r_i$ to $n_{t+i}=2^{t-2+i}+r_i$ through $i\le t-4$. Thus the [periodic search](UmbellulariaPeriodic.lean) starts from $r_0=1$ and branches only on the next bit of $r_i$. [Two filters](UmbellulariaFilters.lean) reject forbidden residues of the high and low prefixes.
- Powers of 2 repeat modulo all the relevant odd moduli with period dividing 60. The [table](UmbellulariaTable.lean) uses $b=26+((t-26)\bmod60)$, $l=h\bmod60$ and $E=e\bmod60$. It first tests through $i=\min(b-4,51)$. The 15 possible values of $b$, 15 of $l$ and five of $E$ give 1,125 triples.
- The independent calculation leaves only $(46,17,19)$, $(58,17,19)$ and $(58,53,7)$ at that step. When $t\ge120$, the extra low test modulo 61 through $i=51$ rejects all three. Below 120, $t=b$ or $t=b+60$. A [second search](UmbellulariaShort.lean) follows both prefixes, checks the possible endpoint and rejects those six starts by depth 124. [The path lemma](UmbellulariaPath.lean) proves it covers every eligible record.

The [exclusion theorem](UmbellulariaExclusion.lean) combines the rows proved by Lean's kernel with the path lemmas. It excludes $p_{t-2}=2^{t-2}$, which already yields exponent $t-5$ after rounding.

## Four more bits

Suppose instead $p_{t-6}=2^{t-6}$. Write $p_{t-1}=2^{t-1}+r$. The first exclusion and the prefix length give $2\le r<32$. The exact prefix identity gives $n_t=2^{t-2}+r$. The [congruence argument](UmbellulariaDeeper.lean) shows that $Z=\lfloor(d-1)/2^{m-t}\rfloor$ satisfies

$$
Z+2\equiv r\pmod {16},\qquad Z\equiv r+6\pmod {15}.
$$

For $2\le r<114$ the residue of $\lfloor Z/16\rfloor$ modulo 15 is between 8 and 14, outside $\{0,1,3,7\}$. This contradiction excludes the prefix at depth $t-6$. Rounding that depth down to 1 modulo 4 gives $t-9$.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 12 new modules and 37 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `TradescantiaPrimes` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `TradescantiaPrimes` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
