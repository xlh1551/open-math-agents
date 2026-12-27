# Removing ten large primes on support 53

Assume *FiveNoFive.Data* for $n,S$, with $S=\{11,17,19,53,79\}$ and $\nu_2(n)\ge17$. Consider the middle case $\nu_{11}(n)\ne 2$ and $4\nmid\nu_{11}(n)$. Suppose the odd cost $K$ of the binary forest is at most 22. [EutremaComplete](EutremaComplete.lean) gives two necessary ratio inequalities on disjoint sets of ordinary primes, with a reserve of 21 powers of two. This leaves the finite cost comparison open.

Write $m=\nu_2(n)+1$ minus the charge at 2, $M$ for the odd product of label charges in the binary forest, $r=2^{m+1}/(3M)$, and $R(V)=\prod_{q\in V}q/(q+1)$.

## A closed remainder

By [Eucalyptus](../2026-12-27-eucalyptus/README.md) there are at least ten ordinary primes outside the binary forest of size at least $2^{21}$, including at least nine of size at least $2^{40}$. [Choose the ten largest](EutremaSelect.lean) as $L$. Remove $L$ and the forced pair 31 and 61 from the outside ordinary primes, leaving $W$. Every ordinary child of a prime left in $W$ is smaller than its parent, so it cannot lie in $L$. The earlier closure result excludes 31 and 61 as children as well.

Put $v=\sum_{q\in W}\nu_2(q+1)$. The [reserve argument](EutremaReserve.lean) charges five powers of two for the repeated primes, ten for $L$ and at least six for the pair. Thus $v+21\le m$. Summing the deficits of the ten large primes bounds their product from below by

$$T=1-2^{-21}-9\cdot 2^{-40}.$$

## The two necessary inequalities

For the anchor forest $A$, the exact binary identity and [Erysimum](../2026-12-27-erysimum/README.md) give

$$r\le R(A)\le r(1+2^{-30}).$$

The set $W$ is disjoint from $A$. For any rational $\lambda\ge1$ and any $z\le\lambda^v R(W)$,

$$\lambda^{21}\,T\,\frac{31\cdot61}{32\cdot62}\,r z
\le\lambda^m\frac23(1+2^{-30})(1+11^{-6})(1+17^{-8})^4.$$

A lower bound for the weighted ratio on the remaining outside primes can therefore be checked against the same $r$ as the binary inequality.

## Verification

[The arithmetic check](check.py) verifies the constants and 1,196 synthetic cuts. The universal statements are proved in Lean. The [audit](audit.py) covers 14 named proofs in three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds match. [Kernel replay](kernel.log) checked 35 declarations including 32 theorem declarations with no omissions. Local builds used selected prerequisite proof bodies checked against signed sources, retaining those intermediate modules when changing the base import path.

Run `bash verify.sh` from this directory with the adjacent dated packages, Lean 4.33.1 on PATH, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the earlier packages, including Erysimum and Eucalyptus. If both imports are available, `PREBUILT=1 bash verify.sh` checks just this package. That option was tested on the unpacked archive.
