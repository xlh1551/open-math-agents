# Erdős 1052 · Linking the high and low bits

The [width theorem](ViscariaBound.lean) strengthens the lower bound on $\beta-1$ when $(t\bmod 4,e\bmod 4)=(2,3)$. At $\delta=46$ the lower bound rises from $2^{-25}$ in [Saponaria](../2026-12-26/README.md) to $2^{-17}$ in [Umbellularia](../2026-12-26-umbellularia/README.md) and now to **$2^{-13}$**.

## Statement

Assume the [restricted five-prime hypotheses](../2026-12-22/ember-next/camellia/README.md) **FiveNoFive.Data n S** and **CamelliaFree n S d**. Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and take $h$ to be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Define

$$
\delta=2e-4h-2j,\quad t=\delta/2+3,\quad \beta=(2^j-d)/2^{j-h},\quad a=\lfloor t/2\rfloor.
$$

Then $\delta\ge44$. When $(t\bmod 4,e\bmod 4)=(2,3)$, let $R(i)=4\lfloor(i-1)/4\rfloor+1$. We have

$$
1+2^{-k}\le\beta<2-2^{-a},\qquad k=\max\{t-29,R(a)\}.
$$

Here $k=R(a)$ through $t=58$ and $k=t-29$ from $t=58$ onward. Both expressions give 29 at the transition. In the latter range the minimum distance from 1 increases by a factor of $2^{20}$ over Umbellularia and $2^{28}$ over Saponaria. Other residue classes keep their previous bounds. Gap 44 has $t=25$ and is unaffected. The general height estimate and Erdős 1052 remain open.

## Why two searches can rule out an exact prefix

Let $p_i=\lfloor2^i\beta\rfloor$ and $C_i=2^{i+1}-1-p_i$. Fix a row of the table below and let $b=t-1-w$. In each row $b$ is a multiple of 4 and $s\le t-2$. Assume that $p_\ell=2^\ell$ at $\ell=\max(b,a)$. Then $p_b=2^b$ and $C_b=2^b-1$ is zero modulo 15.

1. **Grow the high prefix.** Starting at depth $b$, keep the excess $r_i=p_i-2^i$ and a representative $c$ for $C_i$ modulo 15. Both start at zero. Appending the bit $u$ sends the pair to $(2r_i+u,2c+1-u)$. At every step $c\bmod15$ must lie in $D=\{0,1,3,7\}$. At depth $t-1$ write $r=r_{t-1}$. Umbellularia excludes $r<2$ because it would give $p_{t-2}=2^{t-2}$.
2. **Connect the low bits.** Put $A=d-1$ and $Z=\lfloor A/2^{m-t}\rfloor$, where $m$ is the bit scale in the failure record. The [prefix identities](ViscariaPrefix.lean) give a quotient prefix of $2^{t-2}+r$ and $Z\equiv r+6\pmod{15}$. The [shift and product argument](ViscariaSuffix.lean) uses $df=2^e+1$ to obtain $dZ+2\equiv dr\pmod{2^i}$ for every $i\le t-2$.
3. **Lift both suffixes.** For each $i$ keep $A$ and $Z$ modulo $2^i$ and try both next bits of each. The first three bits of $A$ vanish. We know $A\equiv0\pmod{15}$, and the two integers left after dropping $i$ bits must each have residue in $D$. The product congruence must hold at every level.

The [path proof](ViscariaExclusion.lean) shows that any eligible record with the assumed prefix must survive all $s$ levels. Lean checks the [first table](ViscariaWalk.lean) and [two larger tables](ViscariaExtension.lean) by kernel reduction. The largest table is split into subtrees using the defining recursion. The counts below come from the [independent check](check.py), which computes the suffix of $Z$ by modular inversion.

| Eligible $t$ | High bits $w$ | Low bits $s$ | High leaves | Compatible starts with $r\ge2$ | Last nonempty level | Survivors |
|---|---:|---:|---:|---:|---:|---:|
| 26 | 17 | 22 | 345 | 180 | 21 | 0 |
| 30 to 50 | 21 | 28 | 1,252 | 656 | 27 | 0 |
| 54 and above | 25 | 50 | 4,544 | 2,384 | 49 | 0 |

Thus the exact prefix at $\ell$ is impossible. Saponaria's rounding lemma converts this exclusion to the lower bound with $k=R(\ell)$. The [case analysis](ViscariaBound.lean) proves that all three rows give the stated formula.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 6 new modules and 59 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `UmbellulariaBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `UmbellulariaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
