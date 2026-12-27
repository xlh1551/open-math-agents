# Erdős 1052 · Exceptional prime exponents

In the restricted five-prime case, **a fixed bound on the width difference leaves only finitely many prime exponents to check**. The count below does not require an upper bound on the exponent. A second theorem lets the width difference grow with the exponent and bounds the fraction of odd residue classes still to check.

## Hypotheses and notation

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d** as in [Camellia](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Here **$e=\nu_2(n)$ is prime**. Write

$$
s=\lfloor\log_2 e\rfloor,\qquad
j=\lfloor\log_2 d\rfloor+1,\qquad
u=\max(0,e-2j),\qquad
t(x)=\lceil5x/18\rceil .
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. The target is **$4h+s\le e+15$**. A failure forces $2j<e$, so using truncated subtraction for $u$ includes the entire opposite side automatically.

## Results

**Counting prime exponents.** For every integer $U\ge8$, [ndn_absolute_uniform](NandinaBound.lean) gives a finite set $F_U$ of primes with

$$
\#F_U\le 3{,}200{,}001\cdot 2^{t(U)}.
$$

Every candidate with $u\le U$ and $e\notin F_U$ satisfies the target. The same set works for all $n,S,d$ at this cutoff.

**Counting residue classes.** For each integer $R\ge4$, [NandinaDensity](NandinaDensity.lean) gives a separate set $E_R\subseteq[0,2^R)$ for each row. The target holds throughout that row's range whenever $e\bmod 2^R\notin E_R$.

| Range | Upper bound on exceptional classes | Lean theorem |
|---|---|---|
| $u\le\max(\lfloor14R/5\rfloor,s+\lfloor R/2\rfloor)$ | $2^{22+\lceil7R/9\rceil}$ | **ndn_uniform** |
| $u\le\max(\lfloor88R/25\rfloor,s+\lfloor7R/10\rfloor)$ | $2^{22+\lceil44R/45\rceil}$ | **ndn_uniform_wide** |

For any integer $b\ge0$, the fraction of the $2^{R-1}$ odd classes that can be exceptional is at most $2^{-b}$ once $9(b+23)\le2R$ in the first row or $45(b+23)\le R$ in the second. The estimates allow for even exceptions as well. At $R=256$ the first row covers $u\le\max(716,s+128)$ with at most $2^{222}$ exceptions among $2^{255}$ odd classes.

Membership in either type of exceptional set gives only a necessary condition for failure. These counts do not give a distribution theorem for primes as $R$ varies. The unrestricted height bound and Erdős 1052 remain open.

## How the two counts fit together

[The witness lemmas](NandinaWitness.lean) show that a failure has odd $u\ge13$ and a quotient $q<2^{u-8}$. With $M=2^u$ and $V=2^{(u+3)/2}$, one of the two integers

$$
3+M-(V+q),\qquad 3+M+V-q
$$

equals $ek$ for some $k>0$. Also $dq\equiv1\pmod{2^u}$. For $1\le a\le u$, the low word $A=(d-1)\bmod 2^a$ is among the words counted by [Mahonia's Quill lemmas](../2026-12-27-mahonia/MahoniaPrior.lean). The number $Q(a)$ of possible words satisfies $33^aQ(a)\le776057\cdot40^a$.

### Widths up to U

Use $a=u-8$. Each allowed word fixes at most one $q$, since $A+1$ is odd and $q<2^a$. Set aside all $e<2^{\lfloor(U+4)/4\rfloor}$ once. Each signed expression $X$ with $0<X<2^{U+1}$ has at most three distinct prime factors at or above this threshold. The witness satisfies this size bound because $0<16ek\le17\cdot2^u$ and $u\le U$. Four such factors would have product at least $2^{U+1}$. The [factor count](NandinaFactors.lean) and [level bound](NandinaLevel.lean) thus charge at most $6Q(u-8)$ primes per odd width.

[The sum over widths](NandinaSum.lean) starts at $u=9$ and advances by two. For the union $S_m$ of the first $m$ levels it proves
$33^{1+2m}\#S_m\le10^7\cdot40^{1+2m}$.
Taking $m=\lfloor(U-7)/2\rfloor$ gives $1+2m+6\le U$. The inequality $10^7\cdot33^6\le3{,}200{,}000\cdot40^6$ and [Mahonia's scale bound](../2026-12-27-mahonia/MahoniaCount.lean) give the stated count after adding back the smaller exponents and filtering to primes.

### Larger widths

Take $U\ge2R$ and $0\le K<R$. When $u>U$ both $M$ and $V$ vanish modulo $2^R$. Put $B=((d-1)\bmod 2^R)+1$ and $r=e\bmod2^R$. [Both signs](NandinaFailure.lean) now give the same condition

$$
1+B(rk)\equiv3B\pmod{2^R}.
$$

If $u\le s+K$, the witness also satisfies $16k\le17\cdot2^K$, hence $0<k<2^{K+1}$. For each allowed $B$ the [Limonium counting lemma](../2026-12-27-limonium/LimoniumFiber.lean) gives at most $2^K$ odd residues $r$ across **all** such widths. Combining them with the residues of the smaller-width candidates gives at most $2^{22+\max(t(U),t(R)+K)}$ classes by [ndn_count](NandinaBound.lean). The two rows specialize $U,K$.

The arithmetic check enumerates 43,690 small quotient and sign pairs, checks 7,200 synthetic congruences, and compares direct enumeration against modular solutions for 1,793 small residue sets. It also checks the scalar bounds through $U=5300$ and $R=1500$. The synthetic tests make no claim about existence of candidates.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 7 new modules and 31 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `MahoniaDensity` import with original upstream objects. It rechecked all 99 constants, including 86 theorem declarations, with no omissions. The count includes generated declarations. The 31 axiom reports cover the named theorems. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `MahoniaDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
