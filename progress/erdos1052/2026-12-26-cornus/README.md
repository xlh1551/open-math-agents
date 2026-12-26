# Erdős 1052 · Propagation through the next square bound

**The exact prefix at depth $t-1$ forces $\lfloor\log_2 e\rfloor\ge5079$**, improving 3790 under the same [Betula hypotheses](../2026-12-26-betula/README.md#statement), including $t\ge68$. The result is conditional on that prefix. The general height estimate and Erdős 1052 remain open.

## Proof

Take the run constructed by [btl_run](../2026-12-26-betula/BetulaRun.lean). Write $a=t+1$, $A=2^a$, $p_k=\lfloor2^k\beta\rfloor$, $n_k=\lfloor(q-1)/2^{m-k}\rfloor$, $Y_k=\lfloor(d-1)/2^{m-k}\rfloor$, $Y=\lfloor(d-1)/2^u\rfloor$ and $W=8Y+1$. Betula gives $1260\mid a$ and $a\ge1260$.

For $0\le i\le a+1$ with $a+1+i\le m$, [crn_repr](CornusLine.lean) gives a common deficit $b_i$ in three identities.

$$
p_{a+i}+1+b_i=2^i(A+1),\qquad
Y_{a+1+i}+1+b_i=2^i W,\qquad
n_{a+1+i}+1+b_i=2^{a+i-1}+2^i.
$$

[Residues modulo 7 and 13](CornusResidue.lean) and the [digit tests](CornusMod.lean) constrain every step $b_{i+1}=2b_i$ or $2b_i+1$. The first nonzero bit can only follow a position congruent to 4 modulo 12. No such bit survives six more steps. The [finite word argument](CornusWalk.lean) uses the phase of $a$ to ensure enough steps for this test, and gives zero deficit through $i=a$.

Set $K=2a+2$, $B=2A^2+2A-1$ and $M=A^2+2A$. The [square inequalities](CornusSquare.lean) now force

$$
p_{K-1+i}=2^i B,\qquad n_{K+i}+1=2^i M
\quad(0\le i\le a,\ K+i\le m).
$$

The [endpoint argument](CornusBound.lean) uses $2^{24}\mid q-1$ and $m\equiv1\pmod4$. The odd prefix at $3a+2$ needs at least 24 remaining bits, so $m\ge3a+29$. Thus $\lfloor\log_2 e\rfloor\ge m+t+11\ge5079$.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 6 new modules and 22 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `BetulaBound` import with original upstream objects. It rechecked all declarations in the new modules except compiler-generated partial recursion helpers, which were omitted from the replay environment. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `BetulaBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
