# Erdős 1052 · Divisibility at the lower endpoint

**For every $t\ge68$, an exact lower prefix at depth $t-1$ forces both $2^{24}\mid d-1$ and $2717\mid d-1$.** Here $2717=11\cdot13\cdot19$. The result is conditional on the prefix. It adds a restriction on possible failures near the lower endpoint and leaves the [gap bound of 56](../2026-12-26-zenobia/README.md) unchanged.

## Statement

Work in the [restricted five-prime upper case](../2026-12-26-zenobia/README.md#statement). In Lean the hypotheses of [arb_primes](ArbutusPrimes.lean) are **PoppyBad e d**, the associated **EndiveRecord** with $j$ and $h$ given by **bayWidth d** and **bayHeight d**, and the two conditions

$$
t\ge68,\qquad p_{t-1}=2^{t-1}.
$$

Here $t=(2e-4h-2j)/2+3$, $\beta=(2^j-d)/2^{j-h}$ and $p_i=\lfloor 2^i\beta\rfloor$ in the available prefix range. The equality says that $1\le\beta<1+2^{1-t}$. The proof makes no assumption about how large $t$ can be.

## Why the last 24 bits vanish

Let $A=d-1$ and $Y=\lfloor A/2^u\rfloor$, with $u=m+1-t$ from the record. The [starting equalities](ArbutusSuffix.lean) give $\lfloor(q-1)/2^u\rfloor=2^{t-3}$ and $Y\equiv0\pmod{15}$. At every $i$ from 0 through 65, put $M=2^i$, $a=A\bmod M$ and $b=Y\bmod M$. Since $i\le t-3$, the [product congruence](../2026-12-26/tradescantia/TradescantiaSuffix.lean) requires

$$
(a+1)b+1\equiv0\pmod M.
$$

Also $a=0$ for $i\le3$. For each $z$ in $\{a,b\}$ there must be a digit $r\in\{0,1,3,7\}$ with $z+Mr\equiv0\pmod{15}$. The [Lean search](ArbutusWalk.lean) checks both new bits at every step. The [independent calculation](check.py) instead recovers $b$ by inverting $a+1$ modulo $M$.

For $p=11,13,17$, [prime avoidance](../2026-12-22/ember-next/saffron/README.md) gives $p\nmid\lfloor A/2^i\rfloor+1$. Consequently the single residue $d\bmod p$ must avoid every value

$$
(A\bmod 2^i)+1-2^i\pmod p,\qquad 0\le i\le65.
$$

The independent check finds 23 candidate suffixes before this test. Ten exhaust every residue for at least one prime. The remaining 13 all have their last 24 bits zero. At least one of these suffixes has exactly 24 trailing zeros. This only describes the finite test. A surviving suffix need not extend to a failure.

## Why three odd primes divide the same integer

For each $p=11,13,19$, powers $2^i$ with $0\le i\le p-2$ cover all nonzero residues modulo $p$. If $A$ were nonzero modulo $p$, some such $i$ would give $A+2^i\equiv0\pmod p$. Because $i\le24$, division by $2^i$ would violate prime avoidance. Applying the [existing lemma](../2026-12-26/tradescantia/TradescantiaPrimes.lean) gives $11\cdot13\cdot19\mid A$. The role of 17 is confined to the suffix test.

This proof does not exclude an exact lower prefix, control the interior of the interval for $\beta$, or resolve Erdős 1052.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 3 new modules and 7 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `ZenobiaBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `ZenobiaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
