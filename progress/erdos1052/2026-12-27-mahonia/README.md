# Erdős 1052 · Fewer exceptional classes for prime squares

For the restricted prime-square case, the **fraction of exceptional odd residue classes tends to zero** as the modulus $2^R$ grows. One set of exceptions covers every candidate at each cutoff. For width difference $u\le R$, at most one odd class in $2^{14}$ can be exceptional when $R\ge128$, and at most one in $2^{42}$ when $R\ge256$. A second estimate allows $u$ to reach $7R/5$.

## Statements

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d**, the restricted five-prime hypotheses of [Camellia](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Write

$$
e=\nu_2(n)=p^2,\qquad p\text{ prime},\qquad s=\lfloor\log_2 e\rfloor,\qquad
j=\lfloor\log_2 d\rfloor+1,\qquad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$.

For each integer $R\ge1$, the [two uniform theorems](MahoniaDensity.lean) give finite sets $E\subseteq[0,2^R)$ with the following guarantees. In each row, every candidate in the stated range with $p\bmod 2^R\notin E$ satisfies **$4h+s\le e+15$**.

| Range | Upper bound on the number of exceptional classes | Lean theorem |
|---|---|---|
| $u\le R$ | $2^{13+\lceil7R/9\rceil}$ | **mhn_uniform** |
| $5u\le7R$ | $2^{13+\lceil44R/45\rceil}$ | **mhn_uniform_wide** |

The first row also retains [Limonium](../2026-12-27-limonium/README.md)'s 97.05% guarantee for odd classes at every $R$. A failure in this range would have to lie in both exceptional sets, so we take their intersection.

There are $2^{R-1}$ odd classes. For each integer $b\ge0$, the exceptional fraction among them is at most $2^{-b}$ once $9(b+14)\le2R$ in the first row or $45(b+14)\le R$ in the second. The count bounds include any even classes in $E$, so the same bounds apply to its odd part. For example, at $R=1024$ the second row covers all $u\le1433$ with at most $2^{1015}$ exceptions among $2^{1023}$ odd classes.

These results count classes for arbitrarily large primes at a fixed cutoff. They give no estimate of how frequently primes fall into the exceptional sets as the cutoff varies. Membership in an exceptional set does not imply failure. The unrestricted height bound and Erdős 1052 remain open.

## Proof

1. **Keep all $R$ bits.** In [MahoniaFailure](MahoniaFailure.lean) choose $K$ with $K+1\le R\le2K+32$ and restrict to $u\le22+2K$. Set aside residues $r=p\bmod 2^R$ below $2^{K+17}$. All remaining primes satisfy $e\ge2^{2K+34}$, so $u+12\le s$ and $R\le j$. A failure must have $u=23+2i$ for some $0\le i<K$.
2. **Fix the low digits of the divisor.** Put $A=(d-1)\bmod 2^R$, $D=A+1$, $M=2^u$ and $V=2^{(u+3)/2}$. The quadratic terms in the quotient congruences are determined modulo $2^R$ by $D$. [MahoniaSign](MahoniaSign.lean) keeps these terms even when $u<R$. There is a positive $c$ with $(15c)^2\le2^{u-12}$, hence $c<2^{i+2}$, satisfying one of the three congruences below modulo $2^R$.

$$
\begin{aligned}
(M+3)D+15Drc &\equiv VD+MD^2+1,\\
VD+MD^2+1+15Drc &\equiv (M+3)D,\\
(1+3M)D+15Drc &\equiv VD+D^2+M.
\end{aligned}
$$

3. **Count the possible prime residues.** Since $D$ is odd, each congruence admits at most $2^{i+1}$ odd residues $r$ as $c$ varies, by Limonium's counting lemma. If $Q$ is the number of permitted $R$-bit words from Quill, [MahoniaLevel](MahoniaLevel.lean) sums over the three equations, the words and $0\le i<K$ to get at most $6Q\,2^K$ residues.
4. **Count the words.** [MahoniaPrior](MahoniaPrior.lean) rechecks 40 earlier theorems from eight files in Wattle, Quill and Quinoa. They use distinct names so the proofs work with selected and full imports. In particular $33^R Q\le776057\cdot40^R$. Since $40^{18}\le33^{18}2^5$, [MahoniaCount](MahoniaCount.lean) bounds $Q$ by $776057\cdot2^{\lceil5R/18\rceil}$. Including the small residues in step 1 gives at most $2^{23+\lceil5R/18\rceil+K}$ exceptions.
5. **Choose the range.** In [MahoniaBound](MahoniaBound.lean) take $K=\lfloor\max(0,W-21)/2\rfloor$ for $W=R$ or $W=\lfloor7R/5\rfloor$. The general implication covers every $u\le W$. For $R<21$ the trivial bound $2^R$ suffices for the two counts. Otherwise substituting $K$ gives the displayed exponents.

The arithmetic check verifies all 17,017 packed weights and their inequalities at the 11,520 unit states. It compares direct enumeration with solutions obtained from the quotient in 5,313 small cases, checks 18,840 synthetic congruences, and tests the integer bounds for $1\le R\le1500$. The synthetic inputs serve only to check the formulas.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 7 new modules and 67 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `LimoniumBound` import with original upstream objects. It rechecked 220 constants including 176 theorem declarations, omitting four compiler-generated partial recursion helpers. This count includes generated declarations. Of the 67 named theorems reported above, 27 are new and 40 come from earlier proofs in MahoniaPrior. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `LimoniumBound` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
