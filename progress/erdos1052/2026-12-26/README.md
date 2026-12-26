# Erdős 1052 · A stronger lower bound by residue class

Suppose a divisor $d$ in the restricted five-prime case violates the proposed height estimate on the side $e<2j$. How close can the normalized difference $\beta$ between $2^j$ and $d$ get to 1? At the smallest remaining gap, $\delta=44$, the new necessary interval is

$$
\frac{513}{512}\ \le\ \beta\ <\ \frac{8191}{4096}.
$$

[The Lean corollary](SaponariaBound.lean) increases the required distance from 1 by a factor of $2^{20}$ compared with [Ruellia](../2026-12-22/ember-next/ruellia/README.md). Whether a failure with that gap exists is open. The general height estimate and the finiteness problem for unitary perfect numbers also remain open.

## Hypotheses and bound

For a putative unitary perfect number $n$, take $d>1$ dividing $2^e+1$ with $3\nmid d$ and zero odd cost on its associated forest. The [restricted hypotheses](../2026-12-22/ember-next/camellia/README.md) are `FiveNoFive.Data n S` and `CamelliaFree n S d`. Here $e=\nu_2(n)$, $j=\lfloor\log_2 d\rfloor+1$ and $h$ is the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. Assume

$$
e < 2j,\qquad 4h+\lfloor\log_2 e\rfloor> e+15.
$$

Define $\delta=2e-4h-2j$, $t=\delta/2+3$, $\beta=(2^j-d)/2^{j-h}$ and $R(i)=4\lfloor(i-1)/4\rfloor+1$. The theorem [spn_width](SaponariaBound.lean) gives

$$
\delta\ge44,\qquad 1+2^{-k}\le\beta<2-2^{-\lfloor t/2\rfloor}.
$$

| $(t\bmod 4,e\bmod 4)$ | Exponent $k$ |
|---|---|
| $(0,1)$ or $(3,3)$ | $4\lfloor(t+5)/4\rfloor+1$ |
| $(2,3)$ | $R(t-1)=t-1$ |
| $(3,1)$ | $R(t-3)=t-6$ |
| All other pairs | $R(\lfloor t/2\rfloor)$ |

The first row retains the earlier lower bound. In the other rows the exponent decreases, which increases the lower bound. For $\delta=44$, $t=25$ puts both possible residues of $e$ in the last row. The exponent falls from 29 to 9.

## Proof outline

Let $p_i=\lfloor 2^i\beta\rfloor$ and $c_i=2^{i+1}-1-p_i$. Write $n_i=\lfloor(q-1)/2^{m-i}\rfloor$ and $y_i=\lfloor(d-1)/2^{m-i}\rfloor$ for the two prefixes in the upper failure record.

1. Suppose $p_a=2^a$ for $\lfloor t/2\rfloor \le a\le t-1$. The [square comparison](SaponariaPair.lean) gives two possibilities for $n_t+c_{t-1}+1$. [The digit constraints](SaponariaStart.lean) exclude the larger one. The sum is exactly $3\cdot 2^{t-2}$, and [the congruence modulo 15](SaponariaShift.lean) leaves just the four pairs in the first three rows.
2. If $a=t-1$, the preceding low prefix and the [late-depth test](SaponariaLate.lean) leave just the first row.
3. In case $(3,1)$, suppose $a=t-3$. Write $p_{t-1}=2^{t-1}+r$, where $0\le r<4$. Both $c_{t-1}$ and $y_t$ [vanish modulo 15](SaponariaResidue.lean). As $c_{t-1}\equiv3-r\pmod{15}$, we get $r=3$. Then $n_t\equiv3\pmod4$ and $y_t\equiv1\pmod4$. The two preceding prefixes force $y_t\equiv1\pmod{15}$, a [contradiction](SaponariaEarlier.lean).
4. [Malva's extension lemma](../2026-12-22/ember-next/malva/MalvaRun.lean) propagates equality from depth $R(i)$ to $i$. Each excluded equality therefore yields a lower bound at the rounded depth. Ruellia supplies the upper bound.

[Further lemmas](SaponariaPersist.lean) propagate the sum identity through $\min(m,2a+2)$. When both starting prefixes vanish modulo 15 and four steps remain in range, one appends `0000` and the other appends `1111`.

## Conditional result for the second row

In the $(2,3)$ case, a prefix equal to $2^{t-2}$ at depth $t-2$ forces $2^{11}$ and $143$ to divide $d-1$. For $t\ge120$ it forces $2^{59}$ and $61$ to divide $d-1$ as well. [Tradescantia](tradescantia/README.md) proves these conditions. The prefix has yet to be excluded.

## Checks

[The arithmetic script](check.py) enumerates the initial residues and the four possible excesses, and compares 8,144 exponent pairs through $t=4096$. The Lean proof has no such upper cutoff.

## Reproduce the checks

The proof uses Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this directory, with Lean in `PATH` and the pinned Mathlib build and packages in `LEAN_PATH`, run

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
(cd tradescantia && python3 -B audit.py && python3 -B check.py)
bash verify.sh
```

The audit compares every public theorem name with its saved axiom report. The arithmetic checks run independently of Lean. The final command builds the portable base, compiles the required earlier declarations and recompiles all 13 Saponaria modules and four Tradescantia modules into a new scratch directory. Set `TMPDIR` to a volume with enough space. For a build with the original project modules, put `FiveBinarySingleCost`, `FiveBinaryDirectParentGap` and their compiled dependencies in `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`.

### Scope of the rebuild

[Camellia](../2026-12-22/ember-next/camellia/README.md) supplies the portable base, including the reachability construction credited to @tctx in `FiveBinarySeedForest`. Its 12 source files include ten unchanged upstream files and two reduced files retaining the definitions used here. [The dependencies](dependencies.tar.xz) contain 1,382 selected declarations from 445 files in the [earlier package](../2026-12-22/ember-next/). They are grouped into 75 Lean modules, followed by a one-line import named `RuelliaUniform`. Source comments identify the files from which the declarations came. The grouping changes the import structure and omits unused results. The full earlier chain was not rebuilt.

[First pass](replay.log) · [Fresh portable replay](fresh.log) · [Original imports replay](original.log) · [Axiom reports](audit.py)

### How the reports were obtained

The selected dependencies were compiled against the portable base. Each of the 17 new sources was then compiled in a fresh directory with that base, and again with the original upstream objects. The latter run reused the grouped dependencies and replaced the two reduced upstream modules with their original counterparts. Both replays reproduced all 39 axiom reports across the two stages. Only `propext`, `Classical.choice` and `Quot.sound` occur.

[KernelReplay.lean](KernelReplay.lean) starts from the imports of the first dependency group, then submits the compiled declarations in order to Lean's kernel. The [replay log](kernel.log) records the check with the original project imports. The checker confirms the presence of every replayed constant in the kernel environment and requires the two main bounds to be theorems. It excludes 23 compiler-generated partial recursion helpers ending in `._unsafe_rec`. None are present in the environment used to recheck the proofs. The checker rejects any other unsafe or partial declaration and any new axiom in the selected modules. To include this check in a local build, set `KERNEL_REPLAY=1` when running `bash verify.sh`.

### Separate exploration

[The proposed next step](exploratory/phase-2-3.md) would improve the second row from $t-1$ to $t-5$. The [Python search](exploratory/phase-2-3.py) tests that proposal. The [Tradescantia proof](tradescantia/README.md) establishes the starting values and both suffix implications. The remaining prefix reductions and searches still need Lean proofs.
