# Erdős 1052 · A stronger lower bound near the endpoint

**For $t\ge68$, the lower bound on $\beta-1$ increases by a factor of 256 in two residue classes, with a factor of 16 in one exceptional subcase.** This is a uniform result for the restricted upper case. It places no upper limit on $t$. The [minimum gap of 56](../2026-12-26-zenobia/README.md) is unchanged. The general height estimate and Erdős 1052 remain open.

## Statement

Use the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) **FiveNoFive.Data n S** and **CamelliaFree n S d**. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Assume $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Set

$$
\delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad \beta=\frac{2^j-d}{2^{j-h}}.
$$

The [theorems btl_width and btl_gain](BetulaBound.lean) give $\delta\ge56$ and

$$
1+2^{-k}\le\beta<2-2^{-\lfloor t/2\rfloor}.
$$

For $t\ge68$ the following rows replace the corresponding [earlier exponents](../2026-12-26-wisteriopsis/README.md). In all other cases $k$ stays unchanged.

| $(t\bmod4,e\bmod4)$ | Additional condition | Earlier $k$ | New $k$ | Factor for the lower bound on $\beta-1$ |
|---|---|---:|---:|---:|
| $(0,1)$ | All | $t+5$ | $t-3$ | 256 |
| $(3,3)$ | Outside the exceptional class | $t+6$ | $t-2$ | 256 |
| $(3,3)$ | In the exceptional class | $t+6$ | $t+2$ | 16 |

The exceptional class requires **all** of

$$
t\equiv-1\pmod{1260},\qquad h\equiv1\pmod{1260},\qquad
e\bmod60\in\{7,31,43\},\qquad e\ge2^{3790}.
$$

These are necessary conditions for an exact prefix at depth $t-1$. The proof does not establish that this class occurs.

## From one exact prefix to eight blocks

Let $p_i=\lfloor 2^i\beta\rfloor$. Suppose $p_{t-1}=2^{t-1}$. The [last exact depth](BetulaRun.lean) $a$ satisfies $t\le a\le t+5$, $4\mid a$ and $p_{a+1}=2^{a+1}+1$. In the failure record put $u=m+1-t$, $Y=\lfloor(d-1)/2^u\rfloor$, $Y_k'=\lfloor(d-1)/2^{m-k}\rfloor$ and $b=a+2-t$.

The [paired prefix identities](BetulaBlocks.lean) show that one integer $r_i$ describes both prefixes for $0\le i\le32$.

$$
p_{a+i}=2^{a+i}+r_i,\qquad Y_{a+1+i}'=2^{b+i}Y+r_i.
$$

Here $r_4=15$, and at each four-bit boundary the next block is either all zeros or all ones. This leaves 128 possible 32-bit words before applying the prime restrictions.

## Classifying the words

[Arbutus](../2026-12-26-arbutus/README.md) gives $11\cdot13\cdot19\mid d-1$. For each of these primes the [shift identity](BetulaFilters.lean) yields

$$
Y+2^e+1\equiv 2^{2h+t-2}+2^{t-3}.
$$

The [finite table](BetulaTable.lean) tests the upper prefix at primes 7, 11, 13, 31 and 41 and the lower prefix at 11 and 13. It includes the initial shifts of $Y$ and all four positions of each block. The [path proof](BetulaPath.lean) shows that every record reaches one of two cases.

* **Four ones followed by twenty zeros.** The zero run forces $19\mid 2^{b+4}Y+15$. When $a=t+5$, this contradicts prime avoidance at $Y+1$. When $a=t$, the remaining residues fail all 27 checks modulo 19. [BetulaZero](BetulaZero.lean) proves the exclusion.
* **At least 28 initial ones.** The table forces $a=t+1$, $60\mid a$, $h\equiv1\pmod{60}$ and the three possibilities for $e\bmod60$. Further tests at 19, 29 and 127 force $18$ and $28$ to divide both $a$ and $h-1$. Their least common multiple with 60 is 1260. Since $a\ge1260$, the scale bound gives $\lfloor\log_2 e\rfloor\ge2a+t+11\ge3790$.

Thus [btl_exact](BetulaCycle.lean) proves that an exact prefix at $t-1$ forces the exceptional class, exactness through $t+1$ and departure at $t+2$. Outside that class the earlier rounding lemma applies at $t-1$. Even within the class, exactness at $t+2$ is impossible because it would imply exactness at $t-1$.

The [independent check](check.py) builds every complete word and tests its prefixes with greatest common divisors. It finds 13 surviving words counted across 11 parameter tuples before the modulo 19 exclusion. It separately tests the 441 candidate pairs $(a,h)$ modulo 1260 that agree with the modulo 60 restrictions. Only $(0,1)$ remains. Lean proves the implications directly and does not use the counts.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 8 new modules and 38 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ArbutusPrimes` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ArbutusPrimes` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
