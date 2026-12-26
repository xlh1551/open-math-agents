# Erdős 1052 · Excluding gap 54

**A failure in the restricted upper case must have gap at least 56.** The [Lean theorem](ZenobiaBound.lean) excludes the next even gap after [Yulania](../2026-12-26-yulania/README.md). Gap 56 is the first value left open here. The general height estimate and Erdős 1052 remain open.

## Statement

Use the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) **FiveNoFive.Data n S** and **CamelliaFree n S d**. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Assume $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$.

Then **znb_distance** gives

$$
4h+2j+56\le 2e.
$$

Thus $\delta=2e-4h-2j\ge56$ and $t=\delta/2+3\ge31$. The theorem **znb_width** also retains the [previous bounds](../2026-12-26-wisteriopsis/README.md) on $\beta=(2^j-d)/2^{j-h}$.

## Two tests for gap 54

Yulania gives $t\ge30$. For $t=30$, follow the high bits $p_k=\lfloor 2^k\beta\rfloor$ and $n_k=\lfloor(q-1)/2^{m-k}\rfloor$ in the failure record. The [search](ZenobiaSearch.lean) begins testing pairs at $k=29$. The [path proof](ZenobiaPath.lean) forces a possible record to terminate at $k=m$ or reach depth 90, unless it meets an excluded prefix first. It includes $p_{29}=2^{29}$ and applies the [Malva exclusion](../2026-12-22/ember-next/malva/README.md) at $k=t+6$.

The [two tests](ZenobiaTest.lean) distinguish a prefix that rules out all continuations from one that only rules out termination.

**Quotient test.** At $k=t+10$, if $n_k=2048N$, the [Nemesia result](../2026-12-22/ember-next/nemesia/README.md) gives $N=\lfloor(q-1)/2^u\rfloor$ and $143\mid\lfloor(d-1)/2^u\rfloor$. Put $\ell=h\bmod60$, $w=e\bmod4$ and $D=d\bmod13$. The shift identity, $df=2^e+1$ and $e\equiv1\pmod6$ give

$$
D\left(2^{(2\ell+t-2)\bmod12}+N\right)
\equiv 2^{3w-2}+1\pmod{13}.
$$

The test checks every $D$ satisfying this congruence against the [Yulania suffix conditions](../2026-12-26-yulania/YulaniaExceptions.lean). Six combinations of $\ell,w,N$ reduce to four distinct pairs. The final column gives the first depth at which no suffix remains.

| $N$ | $D$ | Depth |
|---:|---:|---:|
| 134217920 | 10 | 2 |
| 142737509 | 9 | 6 |
| 313100495 | 9 | 7 |
| 534843329 | 7 | 17 |

**Endpoint test.** Only at $k=m$ do we know $q=n_k+1$ and $u=k+1-t$. For each $i$ through 82, lift $A=(d-1)\bmod 2^i$ by one bit. Its first three bits vanish. At each depth it must satisfy the prefix restriction modulo 15 and

$$
(A+1)^2+2^u\equiv (A+1)q\pmod{2^i}.
$$

Two candidates passed the earlier endpoint checks. The candidate with $m=32$ and $q-1=4161814792$ fails at bit 10. The one with $m=86$ and $q-1=19342813221920458103848960$ survives through bit 81 and fails at bit 82. Both prefixes can still be extended in the search.

The [independent calculation](check.py) counts 1,381 starts and 8,609 live states across the eight possible height residues and two exponent residues. The last live depth is 89. The script uses modular inversion to recover the second suffix from the first. Lean checks the branches directly and does not use the counts. The depth bound on the search places no extra assumption on $m$.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 4 new modules and 20 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `YulaniaBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `YulaniaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
