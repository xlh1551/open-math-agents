# Erdős 1052 · A uniform bound for prime-square exponents

For **every integer $R\ge1$**, at least **97.05% of the odd residue classes modulo $2^R$** guarantee the height estimate for all width differences up to $R$ under the hypotheses below. The same set of classes works simultaneously for all candidates at that cutoff. There is no size restriction on the prime.

## The theorem

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** as in [Camellia](../2026-12-22/ember-next/camellia/README.md). These are the restricted five-prime hypotheses. In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Write

$$
e=\nu_2(n)=p^2,\qquad p\text{ prime},\qquad s=\lfloor\log_2 e\rfloor,\qquad
j=\lfloor\log_2 d\rfloor+1,\qquad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$.

[**lmn_uniform**](LimoniumBound.lean) constructs a set $G_R$ of odd integers in $[0,2^R)$ satisfying

$$
10000\,|G_R|\ \ge\ 9705\cdot2^{R-1}.
$$

For every candidate under the common hypotheses the theorem gives

$$
u\le R \quad\text{and}\quad p\bmod2^R\in G_R
\quad\Longrightarrow\quad 4h+s\le e+15.
$$

The modulus grows with the cutoff. This result counts residue classes. It gives no frequency estimate for primes when $R$ varies with the candidate. Classes outside $G_R$ can also satisfy the estimate. The unrestricted height bound, the cost bound and Erdős 1052 remain open.

## From a hypothetical failure to an exceptional class

[Kigelia](../2026-12-27-kigelia/README.md) used 13 low bits and counted classes modulo 4096 for nine fixed widths. Limonium keeps all $u$ bits and retains the shift $V$ in the congruences. By [Isatis](../2026-12-27-isatis/README.md) and oddness, a failure requires $u=23+2i$ for some $i\ge0$. Set

$$
M=2^u,\quad V=2^{i+13},\quad r=p\bmod2^R,\quad A=(d-1)\bmod M,\quad D=A+1.
$$

First set aside $T_R$, empty when $R<45$ and otherwise the integers from zero up to but excluding $2^{\lfloor(R+13)/2\rfloor}$. This set costs at most $2^R/65536$ classes. In the lower case $2j\le e$, the [Jatropha](../2026-12-27-jatropha/README.md) inequality $100\le s+u$ forces $s\ge u+12$ for $u\le44$. When $s<u+12$ and $u\le R$, one has $R\ge45$ and $p^2<2^{R+12}$, putting $r$ in $T_R$. This handles the lower negative sign without an extra assumption on $p$.

Outside $T_R$, [lmn_failure](LimoniumFailure.lean) places each failure in one of three rows with an integer $0<c<2^{i+2}$. The congruences are modulo $M$.

| Case | Necessary congruence | Proof |
|---|---|---|
| $2j\le e$, positive sign | $3D+15Drc\equiv VD+1$ | [lmn_lower](LimoniumLower.lean) |
| $2j\le e$, negative sign | $VD+1+15Drc\equiv3D$ | [lmn_lower](LimoniumLower.lean) |
| $e<2j$ | $15rc\equiv A+V$ | [lmn_upper](LimoniumUpper.lean) |

The lower quotient satisfies $dq\equiv1\pmod M$. Multiplying the signed relation $V+q=M+3\pm15pc$ by $d$ gives the first two rows. On the upper side $q\equiv d\pmod M$ and $1+3M+15pc=V+q$ give the third. The size estimates imply $(15c)^2\le2^{u-12}$. At $c=2^{i+2}$ the square would already be $3600\cdot2^{2i}$, exceeding $2048\cdot2^{2i}$.

## Counting residues

1. **Possible words.** Since $8\mid A$, write $A=8x$. The low binary digits of $x$ can be read in blocks of a single zero or four ones, allowing a truncated last block of ones. [LimoniumWords](LimoniumWords.lean) bounds their number at length $n=u-3$ by $F(n)$, where $F(0),\ldots,F(3)=1,2,3,4$ and $F(n+4)=F(n+3)+F(n)$. [LimoniumGrowth](LimoniumGrowth.lean) proves $2\cdot21^n F(n)\le3\cdot29^n$ for $n\ge4$.

2. **One word and one row.** [LimoniumFiber](LimoniumFiber.lean) bounds the number of odd $r<2^R$ solving $X+Brc\equiv Y\pmod{2^u}$ for some $0<c<2^L$, with $B$ odd and $1\le L\le u\le R$. The bound is $2^{R-u+L-1}$. For a nonempty row, comparison with one solution cancels the odd coefficient and fixes $rc$ modulo $2^u$. If this product is even, divide by two and reduce $L$ and $u$ together. If it is odd, record the odd multiplier and the quotient $\lfloor r/2^u\rfloor$. These determine $r$ uniquely.

3. **One width.** Take $L=i+2$. [LimoniumLevel](LimoniumLevel.lean) takes the union over the words and the three rows. When $u\le R$ the size is at most $3 F(2i+20)\cdot 2^{R-u+i+1}$. A level with $u>R$ is empty.

4. **All widths.** [LimoniumTail](LimoniumTail.lean) sums the levels by finite induction. A union starting at index $i$ has size at most
$$
\frac{2^R}{68}\left(\frac{841}{882}\right)^i.
$$
The proof uses integer inequalities throughout. [lmn_tail_height](LimoniumBound.lean) retains the decreasing bound for candidates with $2i\le\max(0,u-23)$.

[**LimoniumDensity**](LimoniumDensity.lean) unites the levels starting at zero with $T_R$ to form $E_R$. Since $1/68+1/65536<59/4000$, we get $4000|E_R|\le59\cdot2^R$. Removing $E_R$ from the $2^{R-1}$ odd residues leaves the claimed fraction $1-2\cdot59/4000=0.9705$.

## Independent checks

The [arithmetic checker](check.py) compares word generation with the digit test, checks small congruences by direct enumeration and reconstructs the first four unions, removing overlaps. It also checks the integer estimates for $1\le R\le540$. The following are finite computations of the exception sets defined above. A count of exceptional residues gives an upper bound on classes that could contain a failure.

| $R$ | Words at $u=R$ | Distinct residues at this level | Distinct residues in $E_R$ |
|---:|---:|---:|---:|
| 23 | 907 | 3,628 | 3,628 |
| 25 | 1,728 | 13,824 | 27,980 |
| 27 | 3,292 | 59,914 | 170,578 |
| 29 | 6,272 | 247,768 | 905,114 |

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 10 new modules and 38 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `KigeliaExamples` import with original upstream objects. It rechecked 172 constants including 152 theorem declarations, omitting two compiler-generated partial recursion helpers. This count includes generated declarations. The 38 axiom reports cover the named public theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `KigeliaExamples` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
