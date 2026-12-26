# Erdős 1052 · Excluding gaps 44 and 46

**Any failure in the restricted upper case must have $\delta\ge48$.** The previous lower bound was 44. [The Lean result](XanthocerasBound.lean) rules out the next two even gaps in every residue class, while retaining the bounds on the normalized difference $\beta$.

## Statement

Assume the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) **FiveNoFive.Data n S** and **CamelliaFree n S d**. In particular $d>1$ divides $2^e+1$, $3\nmid d$ and its associated forest has zero odd cost. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$ and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$.

If $e<2j$ and the proposed height bound fails, so $4h+\lfloor\log_2 e\rfloor>e+15$, then **xct_distance** gives

$$
4h+2j+48\le 2e.
$$

Equivalently, the even gap $\delta=2e-4h-2j$ is at least 48 and $t=\delta/2+3$ is at least 27. The theorem **xct_width** also gives

$$
1+2^{-k}\le\beta<2-2^{-\lfloor t/2\rfloor},
\qquad \beta=\frac{2^j-d}{2^{j-h}},
$$

with $k$ as in [Wisteriopsis](../2026-12-26-wisteriopsis/README.md). Gap 48 is the first value left by this estimate. Whether a failure with this gap exists is open. The height estimate in general and the finiteness problem for unitary perfect numbers remain open.

## Two finite searches

[Olearia](../2026-12-22/ember-next/olearia/README.md) gives $t\ge25$. Suppose $t=25$ or $26$. For a candidate record, write $p_i=\lfloor 2^i\beta\rfloor$ and let $n_i=\lfloor(q-1)/2^{m-i}\rfloor$ be the matching prefix of the quotient at scale $m$.

The [path proof](XanthocerasPath.lean) uses two restrictions at $i=t-1$. An exact prefix $p_i=2^i$ would require $t\bmod4$ to be 0 or 3 by [Saponaria](../2026-12-26/README.md). The strict upper estimate from [Ruellia](../2026-12-22/ember-next/ruellia/README.md) supplies the other end. Thus

$$
2^i<p_i<2^{i+1}-2^{i-\lfloor t/2\rfloor}.
$$

This upper cut removes the troublesome near-maximum prefix at gap 44. The square inequalities

$$
p_i^2<2^{i+2}(n_i+1),\qquad 2^{i+2}n_i<(p_i+1)^2
$$

leave at most two adjacent choices of $n_i$ for each $p_i$. The [search](XanthocerasSearch.lean) tries both, branching on subsequent bits and checking the prefix restrictions. It covers both values of $e\bmod4$ and all eight possible residues of $h$ modulo 60.

A candidate must reach a legal endpoint at $i=m$, continue for 60 steps, or meet a listed quotient $N$ at $i=t+10$ with $n_i=2048N$. The search rejects every endpoint and every path of that length after setting the listed hits aside. The endpoint test includes square residues modulo 7, 11, 13, 17, 31, 41, 61 and 331. This argument puts no upper bound on the unknown $m$.

| Gap | $t$ | Starts across residue classes | Last depth outside the listed hits | Depth required to survive |
|---|---:|---:|---:|---:|
| 44 | 25 | 452 | 47 | 84 |
| 46 | 26 | 736 | 84 | 85 |

## Excluding all six hits

Each hit would pass the [Nemesia suffix test](../2026-12-22/ember-next/nemesia/README.md). For a low suffix $A$ of $d-1$, the other suffix $B$ satisfies $(A+1)(N-B)\equiv1\pmod{2^i}$. Since $A$ is even, each $A$ fixes $B$. The independent calculation uses this inverse directly. Lean checks the possible bits of both suffixes and proves **nemClear** for each $N$.

| Gap | $N$ | Depth by which all 11 residue choices fail |
|---|---:|---:|
| 44 | 4,596,736 | 14 |
| 44 | 9,634,816 | 35 |
| 44 | 9,641,401 | 16 |
| 44 | 12,845,056 | 58 |
| 44 | 16,516,096 | 22 |
| 46 | 19,572,080 | 9 |

These counts and depths come from [check.py](check.py). The Lean implication uses the kernel-checked Boolean results and the path proofs. It needs no assumption that the Python counts are correct.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 3 new modules and 24 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `WisteriopsisBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `WisteriopsisBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
