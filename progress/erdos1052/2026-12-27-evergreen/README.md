# Using all ordinary children in the product bound

In the five-base case, let $W$ be a closed set of ordinary primes. For $r\in W$, let $C(r)$ consist of the primes in $W$ that divide $r+1$. Write $Z$ for the terminals, which have no such children. These sets $C(r)$ are pairwise disjoint, since each ordinary prime occurs just once in the unitary perfect identity.

[EvergreenProduct](EvergreenProduct.lean) proves the following inequality. Let $w$ and $a$ be nonnegative rational functions on $W$, and let $b(q)\ge1$. Suppose that for each nonterminal $r$,

$$1\le a(r)w(r)\prod_{q\in C(r)}b(q).$$

Then

$$\prod_{q\in Z}w(q)\le\left(\prod_{r\in W\setminus Z}a(r)\right)\prod_{q\in W}w(q)b(q).$$

Multiply the local inequalities. Disjointness counts every child factor at most once. All unused factors are at least one and can be inserted on the right.

## Two ways to verify a local inequality

[EvergreenSplit](EvergreenSplit.lean) uses the fact that no ordinary prime can occur twice in one shift. If the only child is $q$, then $r+1=qk$ with $k\equiv2\pmod6$, and every prime divisor of $k$ belongs to the five repeated primes or is 2.

If there are two or more children, take two of them with $q<p$. Then $r+1=2qp$ or $r+1\ge4qp$. It suffices to check the product with just $b(q)b(p)$ because any other child factors are at least one.

[EvergreenComplete](EvergreenComplete.lean) applies the reductions to the binary bound with $w(q)b(q)=q/(q+1)$. It also transfers the product bound into [Eutrema](../2026-12-27-eutrema/README.md) for the outside primes, where $w(q)b(q)=\lambda^{\nu_2(q+1)}q/(q+1)$ and $a(r)=1$. The local inequalities remain hypotheses. Instantiating them with finite tables and verifying the cost enumeration remain open.

## Verification

[The independent checks](check.py) exercise the product argument. The [audit](audit.py) covers nine named proofs in three modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds match. [Kernel replay](kernel.log) checked 17 declarations including 17 theorem declarations with no omissions. Local builds used selected prerequisite proof bodies checked against signed sources, retaining those intermediate modules when changing the base import path.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the earlier packages through Eutrema. With EutremaComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. That option was tested on the unpacked archive.
