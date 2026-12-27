# Erdős 1052 · A gap bound for every width

Under the restricted five-prime hypotheses, **every failure** of the height estimate $4h+s\le e+15$ satisfies

$$
4h+2j+72\le 2e.
$$

On the side $2j\le e$ the stronger constant is **84**. Consequently, the height estimate holds whenever $e+s\le2j+87$ for any width, and whenever $e+s\le2j+99$ on that side.

## Scope

Use **FiveNoFive.Data n S** and **CamelliaFree n S d** from [Camellia](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Set

$$
e=\nu_2(n),\quad s=\lfloor\log_2 e\rfloor,\quad
j=\lfloor\log_2 d\rfloor+1,\quad D=2^j-d.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2 D\rfloor$. The upper side means $e<2j$ and the lower side means $2j\le e$. The earlier [upper-side proof](../2026-12-27-halesia/README.md) already gives the constant 72 there. The [new lower-side proof and combination](IsatisBound.lean) establish the two gap bounds above.

## Where the height estimate now holds

Each row is sufficient for $4h+s\le e+15$ under the common hypotheses.

| Exponent condition | Width condition | Lean theorem |
|---|---|---|
| Any | $e+s\le2j+87$ | [ist_height](IsatisBound.lean) |
| Any | $2j\le e$ and $e+s\le2j+99$ | [ist_wide_height](IsatisWide.lean) |
| Any | $u=e-2j\ge0$, $u\equiv2\pmod3$, $e+s\le2j+101$ | [ist_residue_height](IsatisWide.lean) |
| $e<2^{91}$ | $e\le2j+12$ | [ist_near](IsatisWide.lean) |
| $e<524288$ or $4h=e+1$ | $e\le2j+84$ | [ist_wide_edge](IsatisWide.lean) |
| $e$ prime | $e\le2j+54$ | [ist_wide_prime](IsatisWide.lean) |
| $e$ a prime square | $2j\le e+26$ and $e\le2j+22$ | [ist_square_window](IsatisRange.lean) |
| $e$ a prime square below $2^{133}$ | $e\le2j+22$ | [ist_square_height](IsatisRange.lean) |

The earlier [Yucca](../2026-12-22/ember-next/yucca/README.md) constants were 38 for prime exponents and 52 for the small-exponent or equality case. Without a width condition, [ist_bound](IsatisRange.lean) and [ist_wide_bound](IsatisWide.lean) give respectively

$$
4h+\min(e+s,2j+87)\le 2e+15,
$$

$$
4h+\min(e+s,e+90,2j+99)\le 2e+15.
$$

The unrestricted height estimate, the original cost bound and Erdős 1052 remain open.

## Why checking 41 lengths suffices

Suppose the height estimate fails on the lower side. Write $u=e-2j$, $g=e+4-4h$ and $2m=u+g$. The [data lemma](IsatisData.lean) gives an odd positive $u$ and a quotient $q$ with

$$
2^u D^2+1=dq,\qquad q<2^m,\qquad m+2h=j+u+2.
$$

The previous quotient bound $49\cdot2^{(u+1)/2}<32q$ forces $q\ge4$ and $m\ge3$. Since $2e-4h-2j=2m-4$, a violation of the proposed gap 84 would have $m\le43$. Thus it suffices to exclude the lengths from 3 to 43. This reduction places no upper bound on $e$.

### Prefixes and quotient

At depth $k$ use the prefix $P=\lfloor D/2^{j-h-k}\rfloor$. It starts at depth two with one of $4,5,6,7$. The [prefix proof](IsatisHigh.lean) gives both

- $(2^{k+1}-1-P)\bmod15\in\{0,1,3,7\}$,
- $2^{h+k}-P$ is nonzero modulo each of $7,11,13,31,41$.

The [tree proof](IsatisTree.lean) reuses Halesia's rule for counting forced zero bits. At depth $m$ the inequalities $P^2<2^{m+2}q$ and $2^{m+2}(q-1)<(P+1)^2$ leave at most two consecutive integers for $q$. The quotient is odd. With $F=\lfloor P^2/2^{m+2}\rfloor$ the [only possibility](IsatisGate.lean) is $q=F+1+(F\bmod2)$.

The [residue calculation](IsatisPhase.lean) uses $d\equiv1\pmod{120}$, $h\equiv1\pmod4$ and $e\equiv1\pmod6$. It gives $u\equiv4h+2m+1\pmod6$ and $q\equiv2^u(2^j-1)^2+1\pmod{120}$. Only the three choices $1,3,5$ are needed to represent odd $u$ in the last expression, since $2^{u+4}\equiv2^u\pmod{120}$ for $u\ge3$. The [start test](IsatisStart.lean) enumerates the permitted $u$ with $u+3\le2m$.

### Square tests and low bits

The [identity](IsatisSquare.lean)

$$
(2\cdot2^uD+q)^2+2^{u+2}=q^2+2^{m+2h}q
$$

gives necessary square tests modulo $7,13,31,41$. Finally at depth $i$ the [low-bit proof](IsatisLift.lean) takes $a=(d-1)\bmod2^i$ and requires

$$
2^u(a+1)^2+1\equiv(a+1)q\pmod{2^i}.
$$

The first three bits of $a$ vanish. At every depth $-a/2^i$ modulo 15 belongs to $\{0,1,3,7\}$, using the inverse of $2^i$ modulo 15. Both extensions are tested up to depth 82, which is available because $j\ge82$. Lean proves that any actual counterexample survives these tests. Kernel reduction proves that no such path exists.

## Arithmetic cross-check

The [independent checker](check.py) compares direct prefix enumeration with the forced-bit rule at every depth. It reads the entire interval of possible quotients, verifies the residue masks and checks both children of every low word. It also repeats the exclusion without requiring any of the four square tests. The counts below use the eight residues of $h$ modulo 60.

| Lean table | Residues | Prefixes | Candidates before square tests | After square tests |
|---|---|---|---|---|
| [A](IsatisRowsA.lean) | 13, 17 | 86,719 | 22,299 | 1,220 |
| [B](IsatisRowsB.lean) | 1, 37 | 92,107 | 27,617 | 1,467 |
| [C](IsatisRowsC.lean) | 29, 41 | 77,090 | 18,385 | 882 |
| [D](IsatisRowsD.lean) | 49, 53 | 95,949 | 22,675 | 1,155 |
| Total | All eight | 351,865 | 90,976 | 4,724 |

The latest rejection was at depth 82 without square tests and 67 with them. The Lean proof uses no Python output.

## Consequences for the exponent

A failure requires $g\le s-12$. On the lower side $g+u\ge88$, hence $u+s\ge100$. When $u\equiv2\pmod3$, equality $u+g=88$ would force $g\equiv2\pmod3$. Since $u+g$ is even, $u+g\ge90$ and $u+s\ge102$ in this case. This excludes $u=11$ when $e<2^{91}$. When $4h=e+1$ we have $g=3$, so $u\ge85$. The earlier [Iris result](../2026-12-22/ember-next/iris/README.md) forces this equality at any failure below $e=524288$.

For prime $e$, Jade gives $u\ge s+3$. Thus odd $u$ is at least 53. At $u=53$ we get $35\le g\le38$, and $g$ is odd with $g\not\equiv2\pmod3$. This leaves $g=37$, which forces $e\equiv5\pmod8$ and $s\ge49$. Xenon's restriction for $u\le s+4$ then requires $u\equiv3\pmod4$, contrary to $u=53$. The [prior module](IsatisPrior.lean) rechecks 58 earlier theorems needed by the prime argument, including those from Jade and Xenon. The verification counts include those theorems.

For prime-square $e$, the lower side has $s+10\le\max(2u,u+g)$ by Nerine. Together with $g\le s-12$ and $u+s\ge100$, this excludes $u\le21$. The upper-side result requires $2j\ge e+27$ and $e\ge2^{133}$ on failure. The [combined result](IsatisRange.lean) gives the last two rows of the height table.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 17 new modules and 656 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `HalesiaSharp` import with original upstream objects. It rechecked 1,587 constants including 1,547 theorem declarations. It omitted two compiler-generated partial recursion helpers. The kernel count includes generated theorems, while the axiom reports cover the 656 named public theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `HalesiaSharp` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
