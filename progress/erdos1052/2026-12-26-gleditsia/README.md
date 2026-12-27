# Erdős 1052 · Excluding gaps 56, 58 and 60

**Any remaining failure in the restricted upper case satisfies $4h+2j+62\le 2e$.** The proof combines a forward search with a backward search. At their meeting point, both must agree on the same pair of residues modulo 7 and on the same pair modulo 13.

## Statement

This concerns the restricted five-prime case. Here $d>1$ divides $2^e+1$, $3\nmid d$, and the prime labels reachable from the ordinary prime divisors of $d$ have zero odd cost.

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** from [Camellia](../2026-12-22/ember-next/camellia/README.md). Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Put

$$
\delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad \beta=\frac{2^j-d}{2^{j-h}}.
$$

[Zenobia](../2026-12-26-zenobia/README.md) proved $\delta\ge56$. Since $\delta$ is even, excluding $t=31,32,33$ gives $\delta\ge62$, or $t\ge34$. The [final theorems](GleditsiaBound.lean) give the linear inequality in **glt_distance** and retain the [Erica estimates](../2026-12-26-erica/README.md) for $\beta$ in **glt_width**. The [uniform bound](../2026-12-26-forsythia/README.md) still applies at $t\ge68$.

The general height estimate and Erdős 1052 remain open.

## Why the two searches must agree

In the Endive record, $u=2j-e$ in this case. Write $A=d-1$, $Y=\lfloor A/2^u\rfloor$ and $N=\lfloor(q-1)/2^u\rfloor$. Start at depth $t-1$ and read $L=22$ more bits of the quotient. If the record ends earlier, the [path proof](GleditsiaPath.lean) uses Zenobia's endpoint test. If it reaches the cut, including equality, the observed prefix is $2^L N+z$ with $0\le z<2^L$. For every $0\le i\le L$, the [shift identity](GleditsiaCut.lean) gives

$$
\left\lfloor A/2^{u-i}\right\rfloor
=2^iY+\left\lfloor z/2^{L-i}\right\rfloor.
$$

The exact relation $dY+2^e+1=d(2^{2h+t-2}+N)$ links $A$ and $Y$. For each prime $p$ in $\{7,13\}$, [glt_link](GleditsiaLink.lean) and [glt_pairs](GleditsiaLists.lean) allow us to enumerate the residue of $A$ and recover the residue of $Y$ using the inverse of $A+1$. The shift identity removes pairs that violate prime avoidance on any observed prefix.

Now read the low bits in the other direction. At depth $i\le64$, [glt_node](GleditsiaNode.lean) requires $a=A\bmod 2^i$ and $b=Y\bmod 2^i$ to pass the digit tests and satisfy

$$
(a+1)b+1\equiv(a+1)N\pmod{2^i}.
$$

A candidate residue pair $(U,G)$ for prime $p$ must also satisfy $U+2^i\not\equiv a$ and $G+2^i\not\equiv b$ modulo $p$. Each child inherits only the pairs that remain possible. [glt_lift and glt_test](GleditsiaLift.lean) prove that the true pair for each prime would survive every step. The final test checks which residues of $A$ remain possible modulo 11.

## Finite checks

[The search](GleditsiaSearch.lean) uses [verified lookup masks](GleditsiaMask.lean) for the initial residues modulo 120. It also reuses the earlier tests at $t+6$ and $t+10$. The [first](GleditsiaFirst.lean), [second](GleditsiaSecond.lean) and [third](GleditsiaThird.lean) groups cover all eight admissible height residues modulo 60. Lean proves emptiness by kernel reduction. The counts below come from the independent Python check, which computes $b$ from $a$ by modular inversion. At every cut the checker also compares the two prime lists with a direct enumeration of all residue pairs.

| $t$ | Starts | States at the cut | Backward nodes visited | Words rejected at 64 bits by 11 | Earlier endpoint cases |
|---:|---:|---:|---:|---:|---:|
| 31 | 1,611 | 123 | 2,172 | 0 | 1 |
| 32 | 1,540 | 79 | 1,677 | 6 | 1 |
| 33 | 2,181 | 65 | 923 | 0 | 0 |

Both earlier endpoint cases fail their own suffix test. Of the 267 states at the cut, 24 have an empty list before the backward search begins. Only two states reach depth 64, both at $t=32$. Together they leave six words, each of which excludes every residue modulo 11.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 13 new modules and 87 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ForsythiaUniform` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ForsythiaUniform` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
