# Erdős 1052 · Height estimates for prime-square exponents

Suppose **FiveNoFive.Data n S** and **CamelliaFree n S d** hold as in [Camellia](../2026-12-22/ember-next/camellia/README.md). These are the restricted five-prime hypotheses. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Write

$$
e=\nu_2(n)=p^2,\quad p\text{ prime},\quad s=\lfloor\log_2 e\rfloor,
\quad j=\lfloor\log_2 d\rfloor+1,\quad D=2^j-d.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2 D\rfloor$. Each row gives sufficient conditions for **$4h+s\le e+15$**.

| Further assumptions | Width condition | Lean theorem |
|---|---|---|
| $e<2^{93}$ | $e\le2j+30$ | [jtr_height](JatrophaBound.lean) |
| $p\equiv3\pmod4$ and $e<2^{133}$ | $e\le2j+26$ | [jtr_three_height](JatrophaRange.lean) |
| $p\equiv3\pmod4$ and $s\bmod120\notin\{13,61\}$ | $2j-26\le e\le2j+26$ | [jtr_three_window](JatrophaRange.lean) |

For all prime squares with $e\le2j+30$, [jtr_bound](JatrophaBound.lean) gives $4h+\min(s,92)\le e+15$. A failure of the full estimate there requires both $e+4-4h\ge81$ and $e\ge2^{93}$ by [jtr_floor](JatrophaBound.lean). The unrestricted height estimate, the cost bound and Erdős 1052 remain open.

## How the sign restricts the width

The [Isatis](../2026-12-27-isatis/README.md) and [Halesia](../2026-12-27-halesia/README.md) results already cover the required parts of $e<2j$. Consider a failure with $2j\le e$. Put $u=e-2j$, $g=e+4-4h$ and $2m=u+g$. The earlier bounds give $u\ge23$, $2m\ge88$ and $g\le s-12$. There is an odd $q<2^m$ with $dq=2^uD^2+1$.

[The sign argument](JatrophaSign.lean) uses the congruence
$$
q+2^{(u+3)/2}-(2^u+3)=\pm15pk,\qquad k>0.
$$
The left side is $6$ modulo $8$. For the positive sign this forces $k\equiv6\pmod8$ when $p\equiv3\pmod4$, and $k\equiv2\pmod8$ otherwise. The negative sign interchanges the two residues. Now $15pk\le q-1$ for the positive sign and $15pk\le2^u$ for the negative sign. Squaring and using $2^s\le p^2$ gives the alternatives in [JatrophaRange](JatrophaRange.lean).

| $p\bmod4$ | Negative sign | Positive sign |
|---|---|---|
| 3 | $2u\ge s+10$, $u\ge37$ | $2m\ge s+13$, $u\ge25$ |
| 1 | $2u\ge s+13$, $u\ge39$ | $2m\ge s+10$, $u\ge23$ |

For $p\equiv3\pmod4$ and $u\le26$, oddness forces $u=25$, $2m=s+13$ and $g=s-12$. In this equality case $q-1\ge90p\ge127\cdot2^{m-7}$, since $p^2\ge2^{2m-13}$ and $127^2\le2\cdot90^2$. The high prefix $P_7=\lfloor D/2^{j-h-7}\rfloor$ satisfies $2^9\cdot127<(P_7+1)^2$ and $P_7<256$, leaving 254 or 255. The shorter prefixes are maximal. The [prefix tests](JatrophaPrefix.lean) force $h\equiv1\pmod{60}$. Thus $g\equiv1\pmod8$, $g\equiv1\pmod3$ and $g\equiv1$ or $4\pmod5$. This leaves $g\equiv1$ or $49\pmod{120}$. Since $g\ge63$, the first possibility is 121, giving $s\ge133$ and $s\bmod120\in\{13,61\}$. This proves the second and third rows of the first table. For $p\equiv1\pmod4$ and $2m=s+10$ the corresponding prefix $P_5$ is 62 or 63 and $h\bmod60\in\{1,13\}$.

## The four remaining cases for the first row

Suppose $u\le30$ and $g\le80$. Then $59\le g\le80$. The conditions $g\equiv1\pmod8$ and $g\not\equiv2\pmod3$ leave only 73. [JatrophaCorner](JatrophaCorner.lean) combines the prime and residue conditions to give $h\equiv13\pmod{60}$ and $48\le m\le51$ with $u=2m-73$.

[JatrophaTree](JatrophaTree.lean) proves that a failure must occur on one of the branches rooted at $P_2\in\{4,5,6,7\}$, where $P_i=\lfloor D/2^{j-h-i}\rfloor$. At level $m$, let $F=\lfloor P_m^2/2^{m+2}\rfloor$. The interval and oddness give $q=F+1+(F\bmod2)$. After checking the interval and $q\bmod120$, test whether
$$
q^2+2^{m+2h}q-2^{u+2}
$$
is a square modulo each of $7,13,31,41$. This is necessary because $m+2h=u+j+2$ and the expression equals $(2^{u+1}D+q)^2$ by $dq=2^uD^2+1$. For survivors, lift $a=(d-1)\bmod 2^i$ one bit at a time using
$$
2^u(a+1)^2+1\equiv(a+1)q\pmod{2^i}
$$
and the low digit conditions through at most 82 bits.

| $u$ | $m$ | Prefixes at level $m$ | Candidates | After square tests | Last rejection at bit |
|---|---|---|---|---|---|
| 23 | 48 | 30,518 | 606 | 32 | 17 |
| 25 | 49 | 37,028 | 785 | 48 | 33 |
| 27 | 50 | 44,816 | 892 | 50 | 24 |
| 29 | 51 | 54,283 | 723 | 21 | 16 |

[Rows A](JatrophaRowsA.lean) eliminates roots 4, 5 and 6. [Rows B](JatrophaRowsB.lean) eliminates root 7. [JatrophaExclude](JatrophaExclude.lean) applies the table to the path supplied by the coverage proof. The independent checker compares two methods of generating prefixes, tests the full interval for $q$, and tries both extensions at each low bit. Across all levels it visits 309,590 prefixes. All 151 candidates that pass the square tests fail by bit 33.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 9 new modules and 379 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `IsatisWide` import with original upstream objects. It rechecked 872 constants, including 864 theorem declarations, and omitted one compiler-generated partial recursion helper. The kernel count includes generated declarations. The 379 axiom reports cover the named public theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `IsatisWide` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
