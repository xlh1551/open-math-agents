# Erdős 1052 · Counting exceptional exponents at fixed width

For any fixed width cutoff $U$, the number $P$ of exceptional exponents up to $N$ in the restricted five-prime case satisfies

$$
P^{36}\le 2^{1056+5U} N^5.
$$

There is **no factorization condition on the exponent**. This gives growth at most $O_U(N^{5/36})$. A separate result gives a finite bound independent of $N$ for products of two distinct primes whose difference is at most $U$.

## What is counted

Assume **FiveNoFive.Data n S** and **CamelliaFree n S d**, as in [Camellia](../2026-12-22/ember-next/camellia/README.md). In particular $d>1$ divides $2^e+1$, $3\nmid d$, and the labels reachable from the ordinary prime divisors of $d$ have zero odd cost. Write

$$
e=\nu_2(n),\qquad s=\lfloor\log_2 e\rfloor,\qquad j=\lfloor\log_2 d\rfloor+1,\qquad u=|e-2j|.
$$

Let $h$ be the least odd integer at least $j-\lfloor\log_2(2^j-d)\rfloor$. An exceptional pair $(e,d)$ admits some $n,S$ under these hypotheses with $4h+s>e+15$. This is [PoppyBad](../2026-12-22/ember-next/poppy/PoppyData.lean).

[**onc_bounded**](OncidiumProducts.lean) counts exactly the distinct exponents $e\le N$ with at least one exceptional pair satisfying $u\le U$. It proves the displayed bound for every integer $N\ge1$ and $U\ge0$. [Quill's near estimate](../2026-12-22/ember-next/quill/README.md) has exponent $5/18$ in $N$ on the different range $e\le2j+s+12$. The new exponent $5/36$ uses a fixed two-sided width cutoff. The comparison depends on the range and on the factor $2^{(1056+5U)/36}$.

## Products of distinct primes

For $U\ge4$, let $e=pr$ with primes $p<r$. [OncidiumClose](OncidiumClose.lean) counts exactly the exceptional exponents meeting each row's conditions. There is no upper limit on $e$ here.

| Conditions on the exceptional pair and factors | Maximum count | Lean theorem |
|---|---|---|
| $u\le U$, $r-p\le U$ | $2^{30+\lceil25U/36\rceil}$ | **onc_close** |
| $u\le U$, $2j\le e$, $3(r-p)\le U$ | $2^{30+\lceil5U/12\rceil}$ | **onc_lower** |

The [Myrtle estimate](../2026-12-22/ember-next/myrtle/README.md) forces $p<2^{2U}$ on failure in the first row and $p<2^U$ in the second. Since $r=p+(r-p)$, the respective bounds on $s$ are $4U$ and $2U$. This puts the two cases inside the finite counting argument below.

## One residue test for three families

For every integer $R\ge4$, each row of [OncidiumDensity](OncidiumDensity.lean) gives a single set $E\subseteq[0,2^R)$ with the indicated bound. All divisions in the parameters are rounded down.

| Theorem | $T$ | $U$ | $V$ | $K$ | Maximum size of $E$ |
|---|---:|---:|---:|---:|---:|
| **onc_uniform** | $23R/5$ | $R$ | $14R/5$ | $R/2$ | $2^{31+\lceil7R/9\rceil}$ |
| **onc_uniform_wide** | $141R/25$ | $7R/5$ | $88R/25$ | $7R/10$ | $2^{31+\lceil44R/45\rceil}$ |

If $e\bmod2^R\notin E$, then **$4h+s\le e+15$** whenever any of these holds.

- $s\le T$ and $u\le U$, with arbitrary $e$.
- $e$ is prime and $e-2j\le\max(V,s+K)$.
- $e=pr$ for primes $p\le r$ with $r-p\le U$ and $u\le U$.

[The joint test](OncidiumJoint.lean) combines the bounded exponents, [Nandina's prime classes](../2026-12-27-nandina/README.md) and the squares modulo $2^R$ of [Mahonia's prime-base classes](../2026-12-27-mahonia/README.md). Distinct factors in the last family are already covered by $s\le4U\le T$ on failure.

At $R=256$, **onc_at_256** covers all $e<2^{1178}$ with $u\le256$ outside at most $2^{231}$ classes. That is at most **one in $2^{24}$ odd classes**. In general the exceptional fraction among odd classes is at most $2^{-b}$ when $9(b+32)\le2R$ for the first row or $45(b+32)\le R$ for the second.

Class counts give no frequency estimate among actual candidates. Membership in $E$ does not imply a failure. The existence of even one exceptional pair, the unrestricted height bound, the cost bound and Erdős 1052 remain open.

## Counting argument

Set $L=\lfloor\max(0,T+U-12)/2\rfloor$. For any finite set $X$ of exceptional pairs with $s\le T$ and $u\le U$, [onc_pair_count](OncidiumCode.lean) proves

$$
33^L\#X\le2^{31}40^L.
$$

A Quill record has a branch bit, a sample $z$ and an index $m$ satisfying $2m=u+g$, where $g=\max(0,e+4-4h)$. Failure gives $g+12\le s$. Store $\ell=m+\lfloor(T-s)/2\rfloor$ and $i=(T-s)\bmod2$. Then $m\le\ell\le L$ and $s=T+2m-2\ell-i$. The record's branch bit, $m,z$ and recovered $s$ determine the original pair by Poppy uniqueness. The two bits cost a factor of four, while the nested Quill sample sets cost at most $2^{29}(40/33)^L$.

[OncidiumSet](OncidiumSet.lean) chooses one divisor for each qualifying exponent. [OncidiumPower](OncidiumPower.lean) raises the estimate to the 36th power and uses $40^{18}\le33^{18}2^5$. For $T=\lfloor\log_2 N\rfloor$, the resulting power of two has exponent $1116+10L\le1056+5U+5T$ when $T+U\ge12$. Below that threshold the set is empty.

[OncidiumPrior](OncidiumPrior.lean) rechecks 39 earlier named theorems drawn from 24 files in Kalmia, Myrtle, Orchid, Poppy and Quill. Distinct names permit both selected and original imports. The arithmetic check tests 390,640 code headers across 86 rectangles, 56,196 synthetic two-factor congruences and 22,830 rounded power bounds. It checks the distinct-prime and joint exponents through 5,000. The synthetic inputs do not establish any actual exceptional pair.

## Verification

The [first pass](replay.log), [fresh portable build](fresh.log) and [build with original imports](original.log) each passed on 8 new modules and 66 theorem reports. The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The [kernel replay](kernel.log) started from the existing `NandinaDensity` import with original upstream objects. It rechecked all 221 constants, including 205 theorem declarations, with no omissions. This count includes generated declarations. Of the 66 named theorems reported above, 27 are new and 39 come from earlier proofs in OncidiumPrior. Earlier imports were prebuilt using the [selected dependencies](../2026-12-26/README.md#scope-of-the-rebuild). A full rebuild of the earlier chain was outside this check.

With Lean 4.33.1 on `PATH` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on `LEAN_PATH`, run the following commands from this directory.

```bash
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py
bash verify.sh
```

The [independent arithmetic check](check.py) uses Python's standard library. Its [output](independent.log) is saved here. The verification script uses the adjacent December 26–27 packages to build the required imports. Use `CAMELLIA_FULL_UPSTREAM=1` with the original upstream modules on `LEAN_PATH` to replace the portable base. If `NandinaDensity` and all of its imports are already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh` to replay this stage alone.
