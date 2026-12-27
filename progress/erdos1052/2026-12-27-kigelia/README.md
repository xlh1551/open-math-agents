# Erdős 1052 · Testing prime-square exponents by residue class

Kigelia proves a height bound for prime-square exponents with **no upper limit on the exponent**. At width 30 the test covers **1,771 of the 2,048 odd residue classes** of the prime modulo 4096. At width 40 it covers precisely the classes 1359 and 3071.

## Statement and scope

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** from [Camellia](../2026-12-22/ember-next/camellia/README.md). These are the restricted five-prime hypotheses. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Write

$$
e=\nu_2(n)=p^2,\qquad p\text{ prime},\qquad s=\lfloor\log_2 e\rfloor,\qquad
j=\lfloor\log_2 d\rfloor+1,\qquad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The conclusion is

$$
4h+s\le e+15.
$$

For any row below, take $r=p\bmod4096$. The conclusion holds if $u$ is at most the indicated width and **kglClear r a b c** returns true. The final column gives examples that suffice directly, with no further test. [KigeliaWidths](KigeliaWidths.lean) proves the nine implications and [KigeliaExamples](KigeliaExamples.lean) proves the examples.

| Width | $a$ | $b$ | $c$ | Odd classes passing out of 2,048 | Examples of sufficient conditions |
|---:|---:|---:|---:|---:|---|
| 24 | 1 | 0 | 0 | 2,012 | |
| 26 | 3 | 0 | 0 | 1,976 | |
| 28 | 6 | 0 | 1 | 1,907 | $p\equiv7\pmod{16}$ |
| 30 | 12 | 0 | 3 | 1,771 | $p\equiv31\pmod{32}$ |
| 32 | 24 | 0 | 6 | 1,538 | $p\equiv25\pmod{64}$ |
| 34 | 48 | 0 | 12 | 1,081 | $p\equiv45\pmod{256}$ |
| 36 | 96 | 0 | 24 | 521 | $p\equiv47$ or $383\pmod{512}$ |
| 38 | 193 | 1 | 48 | 90 | $p\equiv15\pmod{2048}$ |
| 40 | 386 | 12 | 96 | 2 | $p\equiv1359$ or $3071\pmod{4096}$ |

These are exact counts for this sufficient test. Classes outside the count can still obey the height bound. For example, [Jatropha](../2026-12-27-jatropha/README.md) covers all prime squares below $2^{93}$ with $e\le2j+30$. [Isatis](../2026-12-27-isatis/README.md) covers $2j-26\le e\le2j+22$ at any size. The unrestricted height estimate, the cost bound and Erdős 1052 remain open.

## How to apply the test

Use the two 36-element lists $L$ and $U$ called **kglLow** and **kglHigh** in [KigeliaMask](KigeliaMask.lean). The test passes when all three rows have no hit. Start each search at $w=1$, so a zero cap means an empty search.

| Branch | Multipliers | A hit means |
|---|---|---|
| Lower, positive sign | $w\le a$ | $rw\bmod4096\in L$ |
| Lower, negative sign | $w\le b$ | $-rw\bmod4096\in L$ |
| Upper | $w\le c$ | $rw\bmod1024\in U$ |

[KigeliaTest](KigeliaTest.lean) represents each list by the bits of one integer. It checks that every listed residue sets its bit and defines the count over $r=2i+1$ for $0\le i<2048$. [KigeliaCounts](KigeliaCounts.lean) completes the counts and proves the exact characterization at width 40. The [independent check](check.py) reconstructs both lists and verifies every bit, including the zeros.

## Why a failure forces a hit

[The main reduction](KigeliaSign.lean) starts with a failure $e+15<4h+s$. Both $p$ and $u$ are odd. Put $M=8192$, $B=2^u$, $V=2^{(u+3)/2}$ and $A=(d-1)\bmod M$. By the earlier width bounds $u\ge23$, so $B$ and $V$ vanish modulo $M$. The low digit conditions force $8\mid A$ and require, for each $0\le i\le13$, some $v\in\{0,1,3,7\}$ satisfying

$$
(A\bmod 2^i)+2^iv\equiv0\pmod{15}.
$$

Exactly 36 words pass. Checking $A=8a'$ for $0\le a'<1024$ gives both a $z\in L$ with $(A+1)(3+30z)\equiv1\pmod M$ and a $y\in U$ with $120y\equiv A\pmod M$.

**Lower side, $2j\le e$.** The [lower proof](KigeliaLower.lean) uses $dq=B(2^j-d)^2+1$. Jatropha gives $V+q=B+3\pm30pw$ for some positive odd $w$. Since $dq\equiv1\pmod M$ and $d$ is odd, cancel $d$ to obtain $q\equiv3+30z\pmod M$. Cancelling the factor 30 reduces the modulus to 4096, so $\pm pw\bmod4096\in L$. The positive sign gives $30pw\le q-1<2^m$, where $2m=u+e+4-4h\le s+u-12$. The negative sign gives $30pw\le2^u$ and uses $s+u\ge100$.

**Upper side, $e<2j$.** The [upper proof](KigeliaUpper.lean) uses the [Halesia](../2026-12-27-halesia/README.md) distance bound to obtain $m\ge u+38$. Thus $q>2^{m-2}$ forces the positive sign. Combining the congruences modulo $8$ and $15p$ gives $1+3B+120pw=V+q$ with $w>0$. Here $d\equiv q\pmod M$, so $120pw\equiv A\pmod M$ and $pw\bmod1024\in U$. We have $120pw\le q-1<2^m$ and $2m\le s+u-12$. The upper search includes even multipliers.

**Size of the multipliers.** Since $2^s\le p^2$, a bound $\alpha p\le2^x$ with $2x\le s+b'$ gives $\alpha^2\le2^{b'}$. The three branches therefore give, respectively,

$$
(30w)^2\le2^{u-12},\qquad (30w)^2\le2^{\max(0,3u-100)},\qquad (120w)^2\le2^{u-12}.
$$

For even width $W$ in the table, oddness gives $u\le W-1$. Evaluating at $W-1$ yields the caps $a,b,c$. [KigeliaCaps](KigeliaCaps.lean) connects these bounds to the three searches. The [general height theorem](KigeliaWindow.lean) rules out a failure whenever all three searches pass.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 10 new modules and 48 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `JatrophaBound` import with original upstream objects. It rechecked all 143 constants, including 135 theorem declarations, with no omissions. The 48 axiom reports cover the named public theorems. The kernel count includes generated declarations. The first replay reached the 6,600 MB Lean memory limit at the width-40 count. After a hash check of the original build, the full replay passed with a 6,900 MB limit. The verification script uses that limit. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `JatrophaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
