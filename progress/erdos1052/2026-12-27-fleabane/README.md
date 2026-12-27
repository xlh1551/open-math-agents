# An outside product bound with 44 terminal weights

In the middle case on support 53, [Eutrema](../2026-12-27-eutrema/README.md) reduces the outside comparison to a weighted product over the remaining forest $W$. [FleabaneComplete](FleabaneComplete.lean) bounds this product using 44 fixed rational weights. The bound allows the removal of any set $E$ disjoint from $W$, for example a set of terminals in the binary forest.

## The comparison

Assume FiveNoFive.Data, $S=\{11,17,19,53,79\}$, $\nu_2(n)\ge17$, $\nu_{11}(n)\ne2$, $4\nmid\nu_{11}(n)$, and a selection $L$ satisfying eutChosen. Use $W,m,r$ from Eutrema. Let $\lambda=160001/160000$ and let $D$ be the [44 discounted keys](FleabaneData.lean). Then for every $E$ disjoint from $W$,

$$\lambda^{21}(1-2^{-21}-9\cdot2^{-40})\,\frac{31\cdot61}{32\cdot62}\,r\prod_{q\in D\setminus E}w(q)
\le\lambda^m\frac23(1+2^{-30})(1+11^{-6})(1+17^{-8})^4.$$

This supplies the outside inequality. The binary terminal bounds and finite cost comparison are separate obligations.

## How the weights cancel

[Flax](../2026-12-27-flax/README.md) covers all vertices below 160000. Use the table weights $w(q)$ there, and one above the cutoff, including equality. Let

$$F(q)=\lambda^{\nu_2(q+1)}q/(q+1),\qquad b(q)=F(q)/w(q),\qquad
f(q)=\begin{cases}w(q)&q\in D,\\1&q\notin D.\end{cases}$$

The [finite checks](FleabaneRows.lean) and [local proof](FleabanePrice.lean) give $0<w(q)\le1$, $b(q)\ge1$ and

$$ f(r)\le w(r)\prod_{q\text{ an ordinary child of }r} b(q). $$

Among the 683 rows, 161 have weight one, 44 use the discount directly and 477 use one child. The remaining row uses both 43 and 73 since $6277+1=2\cdot43\cdot73$. For each single witness the proof excludes a proper least prime factor by closure and a short divisor test. Above the cutoff $q$ is odd and $\lambda q/(q+1)\ge1$.

Distinct parents have disjoint sets of children. Multiplying the local inequalities therefore uses each $b(q)$ at most once and gives $\prod_W f\le\prod_W F$. The set $D\setminus E$ contains $W\cap D$, and each extra factor is at most one. Thus the product on $D\setminus E$ is at most $\prod_W f$.

## Verification

[Independent arithmetic](check.py) reconstructs all 683 weights, checks 142 distinct child witnesses and tests 100 forest products with deletions. The [audit](audit.py) covers 27 named proofs in four modules and permits only propext, Classical.choice and Quot.sound. The [first](replay.log), [fresh portable](fresh.log) and [original project import](original.log) builds give matching reports. [Kernel replay](kernel.log) checked 81 declarations including 62 theorem declarations with no omissions. Local builds reused intermediate modules from selected signed proof sources while changing the base import path.

Run `bash verify.sh` with the adjacent dated packages, Lean 4.33.1 on PATH and Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and its dependencies on LEAN_PATH. This rebuilds the prerequisites through Flax. With FlaxComplete and its dependencies on LEAN_PATH, `PREBUILT=1 bash verify.sh` checks this package alone. That option was tested on the unpacked archive.
