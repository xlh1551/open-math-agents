# Ordinary primes outside the binary forest on support 53

Assume `FiveNoFive.Data n S`, $S=\{11,17,19,53,79\}$ and $e=\nu_2(n)\ge17$. The hypotheses on unitary perfection, the repeated odd primes, the exclusion of 5, residues and witnesses remain in force. Write $\alpha=\nu_{11}(n)$.

The binary forest $T$ consists of ordinary prime divisors of $n$ reachable from an ordinary prime dividing $2^e+1$ by following $u\to v$ when $v\mid u+1$. The reachability construction is due to @tctx in Left to Solve PR #72340. An ordinary prime here is a prime divisor of $n$ outside $S\cup\{2\}$. Let

$$K=\sum_{s\in S}\nu_s\left(\prod_{q\in T}(q+1)\right).$$

## Formal results

[The cost estimates](Kerria53Cost.lean) apply without an extra assumption on $\alpha$.

* `kdn_cost` proves that $K\le14$ requires at least **15** ordinary primes outside $T$, or at least **17** if $\alpha=2$.
* `kdn_twelve` proves all four bounds below when $K\le12$. The sets are nested, so the counts cannot be added.

| Minimum prime | Minimum number outside $T$ |
|---:|---:|
| $2^{11}$ | 12 |
| $2^{23}$ | 11 |
| $2^{47}$ | 10 |
| $2^{95}$ | 9 |

[Hawthorn](../2026-12-27-hawthorn53/README.md) gives $K\ge23$ when $\alpha\ne2$ and $4\nmid\alpha$. Thus the two cases relevant here are $\alpha=2$ and $4\mid\alpha$. This package leaves open whether $K=12$ can occur in those cases, and gives no upper bound on $e$.

## How the denominator controls the count

In the case $\alpha=2$ remove 31 and 61 from the ordinary outside primes and remove 11 from $S$. In the other case remove nothing. Call the remaining sets $O$ and $H$, respectively. For any $X\subseteq O$, put $P=O\setminus X$, $m=e+1-\nu_2(\prod_{q\in T}(q+1))$ and

$$M=\prod_{s\in S}s^{\nu_s(\prod_{q\in T}(q+1))},\quad
r=\prod_{p\in X}\frac{p}{p+1},\quad U=\frac M{2^m}
\begin{cases}128/121&\alpha=2,\\1&4\mid\alpha.\end{cases}$$

The correction follows from $122\cdot32\cdot62/(121\cdot31\cdot61)=128/121$.
Write $B$ for the reduced denominator of $U/r$. [Exact cancellation](Kerria53Denominator.lean) yields a natural number $A$ with

$$A\prod_{p\in H\cup P}(x_p+1)= B\prod_{p\in H\cup P}x_p,\qquad x_p=p^{\nu_p(n)}.$$

The [four-base estimate](Kerria53Bound.lean) combines exponent bounds at 17, 19, 53 and 79. Their shifted product exceeds $2^{1564160}$. Coprimality and the Digitalis product bound imply that if $|P|\le k$, then

$$2^{1564160}<((5+k)B)^{2^k}.$$

For instance, $B\le2^{186}$ forces at least 14 remaining primes. For $B\le2^{377}$ it forces at least 13. The constants are checked again by the [integer calculations](check.py).

[Moving a subset into the coefficient](Kerria53Tail.lean) gives a version with a size cutoff $R$. If $|P|\le j$, $R>0$, $B R^{j-k}\le2^h$ (natural subtraction) and `kdnFits h k` holds, at least $k+1$ primes in $P$ are at least $R$. The available $j$ is bounded by subtracting five, the charge $\sum_{p\in X}\nu_2(p+1)$ and a further six in the low case from $m$.

## The next prime

[The interval theorem](Kerria53Gap.lean) restricts the least remaining prime $p$ whenever $U'R<r(R-j)$, where $U'=U(1+2^{-500})$, under the cutoff hypotheses above and the stated budget hypothesis. Write $c=j-(k+1)$. Then $p<R$, $1\le\nu_2(p+1)\le c$, and every odd prime divisor of $p+1$ belongs to $S\cup X$. The theorem gives the lower bound and two upper bounds

$$U<(r-U)p,\qquad (p+1)(ry-U')\le c\,ry,\qquad
y\in\left\{\left(\frac{R}{R+1}\right)^{k+1},1-\frac{k+1}{R}\right\}.$$

This permits testing an empty integer interval before searching over factorizations of $p+1$.

## Two computational examples

[The Python search](examples.py) uses two fixed charge vectors in the order $11,17,19,53,79$ and their listed sets of unavailable binary primes. It assumes the indicated outside catalogue, including the restrictions on factors of shifts divisible by 11 in the low case. It enumerates eligible small primes below 58,000, tracks the availability of their ordinary children and uses the earlier guarantee of ten primes at least $2^{21}$. The first numerical filter uses that fixed cutoff. The next one chooses the cutoff from the reduced denominator. Finally, the interval search uses $h=377$ and $k=12$, allowing all products of the selected primes and the repeated bases with unrestricted odd multiplicities, even if the candidate itself is composite.

| Assumed charges | Initial leaves | Fixed cutoff | Variable cutoff | After interval search |
|---|---:|---:|---:|---:|
| $(0,2,4,2,4)$ with $\alpha=2$ | 25 | 0 | 0 | 0 |
| $(0,4,3,3,2)$ with $4\mid\alpha$ | 22,607 | 446 | 150 | 0 |

These [counts](examples.log) are conditional numerical checks. Lean proves the inequalities independently of Python. A full proof excluding cost 12 would still need coverage of all possible charges and binary choices, together with a certified search.

## Verification

The [audit](audit.py) checks 27 named theorems. The [kernel replay](kernel.log) checked 64 declarations including 59 theorem declarations with zero omissions. The named reports use only `propext`, `Classical.choice` and `Quot.sound` or a subset.

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories to rebuild the prerequisites. With `Kerria41Complete`, `EchinopsComplete` and their dependencies already on `LEAN_PATH`, run `PREBUILT=1 bash verify.sh`. Local checks used a compact cache of earlier proof bodies, freshly built the new modules and repeated the build and kernel replay from the unpacked archive.
