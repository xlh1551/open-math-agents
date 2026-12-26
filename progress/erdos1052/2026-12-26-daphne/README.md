# Erdős 1052 · Excluding the exact prefix

**For every $t\ge68$ under the restricted upper failure hypotheses, $\lfloor 2^{t-1}\beta\rfloor\ne2^{t-1}$.** This removes the exception in the [Betula bound](../2026-12-26-betula/README.md#statement). The argument excludes the prefix even when all the exceptional congruences hold. It leaves open whether those congruences can hold on their own.

## Statement

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d**, as in [Camellia](../2026-12-22/ember-next/camellia/README.md). Write $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$, and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Suppose $e<2j$ and $4h+\lfloor\log_2 e\rfloor>e+15$. Put

$$
\delta=2e-4h-2j,\qquad t=\delta/2+3,\qquad \beta=\frac{2^j-d}{2^{j-h}}.
$$

The [theorems dph_width and dph_gain](DaphneBound.lean) give $\delta\ge56$ and

$$
1+2^{-k}\le\beta<2-2^{-\lfloor t/2\rfloor}.
$$

For $t\ge68$ the lower bound on $\beta-1$ improves by a factor of **256** over [Wisteriopsis](../2026-12-26-wisteriopsis/README.md) in both rows. Relative to Betula the gain is a factor of **16** in the former exception. The remaining bounds agree with Betula.

| $(t\bmod4,e\bmod4)$ | Wisteriopsis $k$ | Betula $k$ | Daphne $k$ |
|---|---:|---:|---:|
| $(0,1)$ | $t+5$ | $t-3$ | $t-3$ |
| $(3,3)$ | $t+6$ | $t-2$ or $t+2$ | $t-2$ |

The minimum gap of 56 is unchanged. The general height estimate and Erdős 1052 remain open.

## Proof of the exclusion

Write $p_k=\lfloor2^k\beta\rfloor$. From $p_{t-1}=2^{t-1}$, [Betula](../2026-12-26-betula/BetulaRun.lean) constructs a run. Use the [Cornus notation and bounds](../2026-12-26-cornus/README.md#proof). In particular, $a=t+1$ is a positive multiple of 1260, $A=2^a$, $m\ge3a+29$, $m\equiv1\pmod4$ and $2^{24}\mid q-1$.

Set $T=A(2A^2+2A-1)+1$, $U=A(A^2+2A)$ and $C=4A^3$. At $k=3a+2+i\le m$ write $P=2^i$. The [two deficits](DaphnePrefix.lean) are defined by

$$
p_{k-1}+1+b_i=PT,\qquad n_k+1+v_i=PU.
$$

Both start at zero and grow by doubling and appending a bit. [Expanding the squares](DaphneSquare.lean) gives $T^2=CU+5A^2-2A+1$ and $2T=C+4A^2-2A+2$. These identities lead to [two ranges for the difference](DaphneRange.lean). The [digit tests](DaphneTests.lean) require both $b_i$ and $2^{1+i}-1-v_i$ modulo 15 to lie in $\{0,1,3,7\}$.

* **If $m\ge4a+4$**, the first four steps force $b_3=0$. At $i=a+2$ the difference $b_i-v_i$ is then 4 or 5. The digit sum is congruent to 11 or 12 modulo 15. Neither sum occurs, giving the [long case contradiction](DaphneLong.lean).
* **If $m<4a+4$**, take $i=m-(3a+2)$. The phase of $m$ gives $27\le i\le a-1$ and $i\equiv3\pmod4$. Here $v_i\le b_i\le v_i+1$, $v_i\equiv0\pmod{15}$ and $2^{24}\mid v_i+1$. The choice $b_i=v_i+1$ would give an even high digit with residue 1, which is forbidden. Equality therefore holds and propagates back through the entire word. The [Cornus word test](../2026-12-26-cornus/CornusWalk.lean) gives $b_{i-6}=0$. This forces $b_i<64$, contradicting $2^{24}\mid b_i+1$. See [dph_short and dph_miss](DaphneShort.lean).

The two cases exhaust every length. Rounding the excluded depth $t-1$ down to $1\bmod4$ gives the exponents in the table.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 7 new modules and 30 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `CornusBound` import with original upstream objects. It rechecked all 146 constants, including 133 theorem declarations, with no omissions. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `CornusBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
