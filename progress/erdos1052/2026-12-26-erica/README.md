# Erdős 1052 · Extending the lower bound in three residue classes

**A hypothetical failure must stay farther from the endpoint $\beta=1$.** In the ranges below, the lower bound on $\beta-1$ increases by a factor between $2^{12}$ and $2^{36}$ over [Daphne](../2026-12-26-daphne/README.md#statement).

## Statement

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** in the [restricted five-prime case](../2026-12-22/ember-next/camellia/README.md). Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$ and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Set

$$
\delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad
\beta=\frac{2^j-d}{2^{j-h}}.
$$

[erc_width and the three gain theorems](EricaBound.lean) give $\delta\ge56$ and

$$
1+2^{-k}\le\beta<2-2^{-\lfloor t/2\rfloor}.
$$

| $(t\bmod4,e\bmod4)$ | Range | Earlier $k$ | New $k$ | Factor |
|---|---|---:|---:|---:|
| $(0,1)$ | $t=68$ | 65 | 33 | $2^{32}$ |
| $(0,1)$ | $t\ge72$ | $t-3$ | $t-39$ | $2^{36}$ |
| $(3,3)$ | $68\le t<132$ | $t-2$ | $t-14$ | $2^{12}$ |
| $(3,3)$ | $t\ge132$ | $t-2$ | $t-18$ | $2^{16}$ |
| $(3,1)$ | $t\ge124$ | $t-6$ | $t-26$ | $2^{20}$ |

Other cases retain the Daphne exponent. The minimum gap of 56 and the upper bound are unchanged. The general height estimate and Erdős 1052 remain open.

## Why a finite search suffices

Write $p_i=\lfloor2^i\beta\rfloor$. Suppose $p_k=2^k$ at a trial depth $\lfloor t/2\rfloor\le k\le t-1$ with $t-1-k\le w$. By [Daphne's exclusion](../2026-12-26-daphne/DaphneShort.lean) and [erc_start](EricaStart.lean),

$$
p_{t-1}=2^{t-1}+r,\quad 0<r<2^w,\quad
\left\lfloor\frac{q-1}{2^{m-t}}\right\rfloor=2^{t-2}+r.
$$

In the failure record write $A=d-1$, $B=\lfloor A/2^{m-t}\rfloor$ and $C=2^{t-1}-1-r$. The possible residues $(r,C,B)$ modulo 15 are

| Phase | Triples |
|---|---|
| $(3,3)$ | $(0,3,0)$ or $(3,0,3)$ |
| $(0,1)$ | $(0,7,0)$ or $(7,0,7)$ |
| $(3,1)$ | $(3,0,0)$ |

For $M=2^i$ with $i\le t-2$, let $a,b,R$ be the residues of $A,B,r$ modulo $M$. The [search](EricaWalk.lean) extends these residues one bit at a time. At each step it checks

$$
(a+1)b+2\equiv(a+1)R\pmod M
$$

and the allowed residues $0,1,3,7$ modulo 15 of the shifted words. When $i<w$, the low $i$ bits of $C$ represent $M-1-R$. At and beyond $w$, the full value of $r$ is known. [erc_node and erc_path](EricaPath.lean) prove that a genuine record passes these tests.

For a small prime $p$, every $j\le i$ rules out the residue $(a\bmod 2^j)-2^j$ for $A$ modulo $p$. If those residues exhaust the field, the word is impossible by [arb_possible](../2026-12-26-arbutus/ArbutusSuffix.lean). The [22-bit search](EricaParity.lean) splits by parity and [selects 75 places to test a prime](EricaPrune.lean). The selector cannot reject a word by itself. [erc_reach](EricaReach.lean) verifies that a genuine record passes the selected tests.

## Independent counts

The Python check builds the high word from the most significant end first. It then lifts $a$ and solves directly for the unique next bit of $b$. It postpones all prime tests until the end and uses no selector. The last column counts final words before applying those tests. All five rows have zero survivors.

| Phase | $w$ | Depth | Starting words | Final words |
|---|---:|---:|---:|---:|
| $(3,3)$ | 10 | 66 | 20 | 4 |
| $(3,3)$ | 14 | 130 | 75 | 14 |
| $(0,1)$ | 31 | 59 | 16,492 | 0 |
| $(0,1)$ | 35 | 52 | 59,863 | 512 |
| $(3,1)$ | 22 | 122 | 657 | 9,689 |

The [31-bit test](EricaTables.lean) provides a separate check using just the digits and the congruence. The stronger [35-bit test](EricaLarge.lean) supplies the $(0,1)$ bound. [erc_exclude](EricaExclude.lean) and [erc_mixed](EricaReach.lean) turn the finite results into prefix exclusions. Rounding each trial depth down to $1\bmod4$ gives the stated $k$.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 10 new modules and 27 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `DaphneBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `DaphneBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
