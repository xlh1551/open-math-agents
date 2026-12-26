# Erdős 1052 · Excluding gaps 48, 50 and 52

**The minimum possible gap in the restricted upper case increases from 48 to 54.** [The Lean result](YulaniaBound.lean) applies to every residue class in the stated setting. Gap 54 is the first value left by this proof. The general height estimate and the finiteness problem for unitary perfect numbers remain open.

## Statement

Assume the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and its associated forest has zero odd cost. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$.

If $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$, then **yul_distance** gives

$$
4h+2j+54\le2e.
$$

In other words, $\delta=2e-4h-2j\ge54$ and $t=\delta/2+3\ge30$. The theorem **yul_width** retains the [previous bounds](../2026-12-26-wisteriopsis/README.md) on $\beta=(2^j-d)/2^{j-h}$. For example, $\delta=54$ would give $t=30$ and

$$
\frac{8193}{8192}\le\beta<\frac{65535}{32768}.
$$

## Covering the three gaps

[Xanthoceras](../2026-12-26-xanthoceras/README.md) gives $t\ge27$. Suppose $t$ is 27, 28 or 29. At depth $i$ write $p_i=\lfloor 2^i\beta\rfloor$ and $n_i=\lfloor(q-1)/2^{m-i}\rfloor$ for the paired prefixes of a possible failure record.

At $i=t-1$, the [search](YulaniaSearch.lean) permits $p_i=2^i$. The reason is that Saponaria's earlier exclusion of this equality depended on the residue class. The strict [Ruellia upper bound](../2026-12-22/ember-next/ruellia/README.md) still gives $p_i<2^{i+1}-2^{i-\lfloor t/2\rfloor}$. For each $p_i$ there are at most two choices for $n_i$ by

$$
p_i^2<2^{i+2}(n_i+1),\qquad 2^{i+2}n_i<(p_i+1)^2.
$$

The [path proof](YulaniaPath.lean) shows that a failure must reach a valid endpoint $i=m$, continue for 90 steps from $i=t-1$, or hit an excluded prefix. At $i=t+6$, the equality $p_i=2^i$ is impossible by [Malva](../2026-12-22/ember-next/malva/README.md). At $i=t+10$ we test $n_i=2048N$ for the listed quotient values. The kernel checks cover all [eight possible height residues](YulaniaRows.lean) modulo 60 and both possible residues of $e$ modulo 4.

| Gap | $t$ | Admissible starts | Last live depth after exclusions | Depth needed for 90 steps | Ordinary quotients | Exceptional quotients |
|---|---:|---:|---:|---:|---:|---:|
| 48 | 27 | 803 | 115 | 116 | 18 | 2 |
| 50 | 28 | 752 | 115 | 117 | 18 | 0 |
| 52 | 29 | 913 | 65 | 118 | 15 | 0 |

These counts come from the [independent integer calculation](check.py). Starts are counted across the height and exponent residue classes. The check reads the entire allowable interval for $n_i$ directly and uses modular inverses for the ordinary suffixes. The Lean proof does not depend on these counts.

## The endpoint and the two exceptional quotients

The [ordinary suffix checks](YulaniaSuffix.lean) exclude all 51 ordinary values of $N$ by the [Nemesia criterion](../2026-12-22/ember-next/nemesia/README.md). The maximum depths needed for the three rows are 58, 53 and 72, respectively. [Three additional arguments](YulaniaExceptions.lean) handle the remaining possibilities.

* Two high prefixes give the same possible endpoint $t=27$, $m=29$, $q-1=528905288$. At this endpoint $u=m+1-t=3$. Put $a=(d-1)\bmod256$. It is a multiple of 8. The product congruence forces $(a\bmod32+1)(32+66113161-a/8)\equiv1\pmod{32}$. Only $a=64$ passes, and it requires a forbidden prefix residue modulo 15. The proof rejects termination at this point and still allows the search to continue past the prefix.
* Both exceptional quotients occur with $t=27$, $e\equiv3\pmod4$ and $h\equiv1\pmod{12}$. The shift identity and $df=2^e+1$ give $d(8+N)\equiv12\pmod{13}$. For $N=62980096$, this forces $d\equiv5\pmod{13}$. The modified suffix test empties by depth 29.
* For $N=67092481$ the same congruence forces $d\equiv10\pmod{13}$. Here the suffix test empties at depth 2.

No permissible endpoint or path of the required length remains. The argument imposes no upper limit on the unknown $m$.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 6 new modules and 76 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `XanthocerasBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `XanthocerasBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
