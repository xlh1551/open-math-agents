# Erdős 1052 · Reversing the prefix search

For the restricted case $(t\bmod 4,e\bmod 4)=(2,3)$, [the new theorem](WisteriopsisBound.lean) raises the required distance of $\beta$ from 1 by a factor of **4,096** for $t\ge82$ compared with [Viscaria](../2026-12-26-viscaria/README.md). It gives the rounded half-depth bound through $t=82$. Viscaria gave it through $t=58$.

## Statement

Use the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) **FiveNoFive.Data n S** and **CamelliaFree n S d**. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$ and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Put

$$
\delta=2e-4h-2j,\quad t=\delta/2+3,\quad a=\lfloor t/2\rfloor,\quad
\beta=\frac{2^j-d}{2^{j-h}},\quad R(i)=4\lfloor(i-1)/4\rfloor+1.
$$

In the residue class above, **wlw_width** proves

$$
1+2^{-k}\le\beta<2-2^{-a}, \qquad k=\max\{t-41,R(a)\}.
$$

For $t=62$ the exponent drops from 33 to 29. At $t=82$ the two terms in the maximum coincide at 41. Other residue classes retain [Saponaria's bounds](../2026-12-26/README.md). This theorem alone does not rule out all failures of the height estimate.

## What is checked

Set $p_i=\lfloor2^i\beta\rfloor$, $A=d-1$, $C=2^t-1-p_{t-1}$ and $Z=\lfloor A/2^{m-t}\rfloor$, with $m$ the scale in the failure record. The [starting lemma](WisteriopsisTables.lean) assumes exact prefixes $p_\ell=2^\ell$ and $p_b=2^b$, with $\ell\ge a$ and $w=t-1-b$. The choices below ensure both by truncating the longer prefix. Write $p_{t-1}=2^{t-1}+r$. By [Umbellularia](../2026-12-26-umbellularia/README.md), $r\ge2$, and the exact prefix gives $r<2^w$.

Viscaria's identities give $C+r+1=2^{t-1}$ and $Z\equiv r+6\pmod{15}$. Both $C$ and $Z$ have residues in $\{0,1,3,7\}$ modulo 15 and their sum is 7 modulo 15. Thus $r\bmod15$ is 1 or 9. For every $i\le t-2$,

$$
(A+1)Z+2\equiv(A+1)r\pmod{2^i}.
$$

The [search](WisteriopsisWalk.lean) builds $r,A,Z$ from their least significant bits together. It stops extending $r$ after $w$ bits. The [complement lemma](WisteriopsisComplement.lean) recovers $C\bmod2^i=2^i-1-(r\bmod2^i)$ while $i<w$. At each step the product congruence and allowed residues of the remaining prefixes must hold. The first three bits of $A$ vanish. The [path theorem](WisteriopsisPath.lean) proves that every eligible record follows the recursion.

| Eligible $t$ | Exact depth $\ell$ | $b$ | $w$ | Low bits | Final test |
|---|---:|---:|---:|---:|---|
| 62 | 32 | 32 | 29 | 60 | High prefixes modulo 7 |
| At least 66 | $\max(t-38,a)$ | $t-38$ | 37 | 62 | Shifted quotients of $A$ modulo 7 |

For $t=62$, Lean verifies that only $r\in\{281155584,281156641,504367104,504368161\}$ could survive. Every one of these gives $p_i\equiv 2^{h+i}\pmod7$ at $i=32,33,49$ respectively for $h\bmod3=0,1,2$. This contradicts the high prefix condition.

For $t\ge66$ the [prime test](WisteriopsisSeven.lean) uses $7\nmid\lfloor A/2^i\rfloor+1$. A candidate for $A\bmod7$ must therefore avoid $(A\bmod 2^i)-2^i$ modulo 7 for every $0\le i\le62$. No candidate survives. The [kernel checks](WisteriopsisRows.lean) divide this calculation into 34 parts by $r\bmod15$ and $(r\bmod 2^{24})\bmod17$. The latter partition only controls memory consumption.

In both cases the assumed exact prefix is impossible. Applying Saponaria's rounding lemma at $\ell$ gives the new exponent. For $t<62$, Viscaria already gives this bound.

The [independent calculation](check.py) first grows the full high prefixes, then solves for the low bits of $Z$ using modular inverses. At width 29, it leaves 16 suffix pairs with the four listed excesses. At width 37, it leaves 224 pairs before the final prime test. It checks the last test by constructing representatives for every extension modulo 7.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 7 new modules and 55 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ViscariaBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ViscariaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
