# Erdős 1052 · One bound for every residue class

**For every $t\ge68$ in the restricted upper failure case,**

$$
1+2^{-(t-18)}\ \le\ \beta\ <\ 2-2^{-\lfloor t/2\rfloor}.
$$

[frs_uniform](ForsythiaUniform.lean) has no residue conditions on $t$ or $e$. Under the same hypotheses, the [Erica bounds](../2026-12-26-erica/README.md#statement) continue to apply wherever they give a larger lower bound. Together they allow the smaller of Erica's exponent and $t-18$.

## Scope

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** from [Camellia](../2026-12-22/ember-next/camellia/README.md). Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Put

$$
\delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad \beta=\frac{2^j-d}{2^{j-h}}.
$$

Only two cases need an improved estimate. In the following rows the factor compares the lower bound on $\beta-1$ with Erica's.

| $(t\bmod4,e\bmod4)$ | Range | Earlier exponent | New exponent | Factor |
|---|---|---:|---:|---:|
| $(3,1)$ | $68\le t<124$ | $t-6$ | $t-18$ | $2^{12}$ |
| $(3,3)$ | $68\le t<132$ | $t-14$ | $t-18$ | $2^4$ |

The result restricts how close a hypothetical failure could come to $\beta=1$. The interval still has an interior. The minimum gap remains 56 and the general height estimate and Erdős 1052 remain open.

## Keeping one more bit

Suppose $t\equiv3\pmod4$, $e\equiv1$ or $3\pmod4$ and $\lfloor2^{t-15}\beta\rfloor=2^{t-15}$. In the notation of [erc_start](../2026-12-26-erica/EricaStart.lean), let

$$
A=d-1,\qquad B=\left\lfloor A/2^{m-t}\right\rfloor,\qquad
N=\left\lfloor(q-1)/2^{m-t}\right\rfloor=2^{t-2}+r,\qquad 0<r<2^{14}.
$$

[frs_dyadic](ForsythiaMod.lean) proves a congruence for the full $N$ that also holds without the exact-prefix assumption. For $i\le\min(x+2,e+1)$ write $M=2^i$ and reduce $A,B,N$ modulo $M$ to $a,b,R$. Then

$$
(a+1)b+2\equiv(a+1)R\pmod M.
$$

The proof uses $B+2f=2^{x+2}+N$ and $df=2^e+1$. Here [frs_mod](ForsythiaMod.lean) supplies enough room for all $i\le302$. Replacing $N$ by $r$ was valid only for $i\le t-2$. Keeping the extra bit lets the search go deeper even for small $t$.

After the lowest 14 bits, $N$ has exactly one further 1, at position $t-2\ge69$, congruent to 1 modulo 4. The [transition rule](ForsythiaBits.lean) permits that bit once at any eligible position, including the possibility that it falls beyond the search depth. The [search](ForsythiaWalk.lean) tests the digits and congruence at every level. A list of suffixes selects when to check a prime. Every such rejection still needs the prime test itself.

The [three finite checks](ForsythiaTables.lean) rule out the following cases. The Python check builds the initial word forwards, fixes the extra position before lifting and tests every available prime as needed. It uses no suffix selector. Each position count includes the case where the extra 1 is unseen.

| Residues $(r,2^{t-1}-1-r,B)$ modulo 15 | Initial words | Position cases | Lean depth | Survivors |
|---|---:|---:|---:|---:|
| $(0,3,0)$ | 25 | 18 | 134 | 0 |
| $(3,0,3)$ | 50 | 18 | 134 | 0 |
| $(3,0,0)$ | 50 | 17 | 130 | 0 |

[frs_path and frs_miss](ForsythiaPath.lean) show that every genuine record with the assumed prefix would have passed one of these checks. Rounding the excluded depth $t-15$ down to $1\bmod4$ gives $t-18$. In all other phases, [frs_outside](ForsythiaUniform.lean) proves directly that Erica's exponent is at most $t-18$.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 6 new modules and 14 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `EricaBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `EricaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
