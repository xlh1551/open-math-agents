# Erdős 1052 · Height bounds on the upper side

The height estimate $4h+s\le e+15$ holds on the restricted upper side for **$e<2^{91}$**. When $e$ is the square of a prime, it holds for **$e<2^{133}$**. The previous explicit [prime-square cutoff](../2026-12-22/ember-next/fennel/README.md) was $2^{85}$. Both cutoffs concern the exponent $e=\nu_2(n)$.

## Scope and statements

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** as in [Camellia](../2026-12-22/ember-next/camellia/README.md). These are the restricted five-prime hypotheses with $d>1$ dividing $2^e+1$, $3\nmid d$, and zero odd cost for the labels reachable from the ordinary prime divisors of $d$. Set

$$
j=\lfloor\log_2 d\rfloor+1,\qquad s=\lfloor\log_2 e\rfloor,
$$

and let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Throughout assume **$e<2j$**.

| Additional condition | Conclusion | Lean theorem |
|---|---|---|
| $e<2^{91}$ | $4h+s\le e+15$ | [hls_height](HalesiaSquare.lean) |
| $e=p^2$ for prime $p$, $e<2^{133}$ | $4h+s\le e+15$ | [hls_sharp_height](HalesiaSharp.lean) |
| None | $4h+\min(s,90)\le e+15$ | [hls_bound](HalesiaSquare.lean) |
| $e=p^2$ for prime $p$ | $8h+\min(2s,s+112)\le2e+30$ | [hls_square_bound](HalesiaSquare.lean) |
| $4h+s>e+15$ | $4h+2j+72\le 2e$ | [hls_distance](HalesiaBound.lean) |

The general height estimate, the cost bound and Erdős 1052 remain open. This step gives no new cutoff on the side $e\ge2j$.

## How the gap gives the cutoffs

Suppose the height estimate fails. Write $g=e+4-4h$, $u=2j-e$ and

$$
\delta=2e-4h-2j=g-u-4,\qquad t=\delta/2+3.
$$

[Gleditsia](../2026-12-26-gleditsia/README.md) gave $t\ge34$. The [finite search](HalesiaBound.lean) below rules out $34\le t\le38$, so $\delta\ge72$ and $g\ge u+76$. The theorem **hls_width** also retains the [Erica](../2026-12-26-erica/README.md) estimates. Since $u\ge1$, the odd number $g$ is at least 77. The earlier Gardenia result gives $g\not\equiv2\pmod3$ and $g\le s-12$. This excludes 77, hence $g\ge79$ and $s\ge91$.

For $e=p^2$ the [Nerine argument](HalesiaPrior.lean) gives $u\ge27$ and $u+g\ge s+14$. Thus $2g\ge s+90$, or $8h+s+82\le2e$. Also $g\ge103$, and $g\equiv1\pmod8$ since $e$ is an odd square and $h$ is odd. This leaves 105 as the first candidate.

At **$g=105$**, the only possibilities are $u=27,29$, or $t=40,39$ respectively. The [residue argument](HalesiaSharp.lean) gives $e\equiv1\pmod4$ and $h\equiv17\pmod{60}$. Indeed $4h=e-101$ gives $h\equiv2\pmod3$. Both primes $p,h$ exceed 5, so the square $e$ must be 4 modulo 5 to avoid $5\mid h$. Hence $h\equiv2\pmod5$. Combining these with the earlier $h\equiv1\pmod4$ gives 17 modulo 60. Two [additional searches](HalesiaEndpoint.lean) exclude these specific cases. They leave other residue classes at $t=39,40$ untouched. The next candidate 113 is 2 modulo 3, so $g\ge121$ and $s\ge133$.

## Finite search

For a high prefix $P$ at depth $k$, the allowed residues of $C=(2^{k+1}-1-P)\bmod15$ are $0,1,3,7$. Appending a bit $b$ sends $C$ to $(2C+1-b)\bmod15$. When $C\ne0$, only $b=0$ is possible. Appending zero at $C=0$ forces three more zeros if the prefix continues. For the zero child the differences tested for divisibility by odd primes simply double. The [tree](HalesiaTree.lean) counts down the forced zeros, and the [coverage proof](HalesiaReach.lean) shows that the actual prefix is included.

At depth $t-1$ the [search](HalesiaSearch.lean) tests both possible floors of the square interval and the initial low residues. As the two prefixes advance together, a nonzero shifted low residue modulo 15 forces the next low bit to be one. The [transition proof](HalesiaStep.lean) justifies the pruning. The [path proof](HalesiaPath.lean) checks early endpoints and uses the Gleditsia search at the cut after $L$ more bits, including equality. A backward extension must respect the same pairs of residues modulo 7 and 13 as the forward prefix.

The [independent check](check.py) enumerates the possible residues at $g=105$, compares both high children with the countdown through depth 37, tests the full set of paired children against the pruned set at every forward state, and checks the modular inverse calculation by enumerating residue pairs. The first five rows cover both odd residues of $e$ modulo 4 and the eight possible residues of $h$ modulo 60 in [A](HalesiaRowsA.lean), [B](HalesiaRowsB.lean), [C](HalesiaRowsC.lean) and [D](HalesiaRowsD.lean). The last two rows cover only the residues forced at $g=105$.

| $t$ | $L$ | Starts | States at cut | Backward visits | Distinct earlier endpoints |
|---|---|---|---|---|---|
| 34 | 49 | 3,035 | 6 | 24 | 2 |
| 35 | 49 | 3,615 | 54 | 295 | 3 |
| 36 | 22 | 3,415 | 140 | 3,078 | 1 |
| 37 | 22 | 4,642 | 74 | 1,101 | 3 |
| 38 | 22 | 6,334 | 218 | 2,746 | 1 |
| 39, special case | 22 | 212 | 6 | 46 | 1 |
| 40, special case | 22 | 174 | 8 | 201 | 1 |

No backward path reached 64 bits. All earlier endpoints failed their own tests. The Lean proof checks the finite cases directly. It does not read the Python results.

[HalesiaPrior](HalesiaPrior.lean) includes 44 earlier theorems from Jade, Kalmia, Lantana, Myrtle and Nerine that were absent from the selected imports. Their names carry the prefix **hlsPrior_**. The verification totals include these rechecked proofs.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 14 new modules and 304 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `GleditsiaBound` import with original upstream objects. It rechecked 792 constants, including 765 theorem declarations, and omitted three compiler-generated partial recursion helpers. The 304 reports above count named public theorems. The kernel count also includes generated theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

The original-import build reached Lean's memory limit on HalesiaRowsD with two workers. The retry used one worker and a 6,850 MB limit for that table, retaining the first eight modules after verifying their hashes. The replay script includes this setting. All three builds used identical Lean sources and produced identical axiom reports.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `GleditsiaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
