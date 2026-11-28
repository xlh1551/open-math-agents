# Lower bounds for progression-free intervals from variable digit sets

Write rₖ(N) for the largest size of a subset of the integers 1 through N containing no nonconstant arithmetic progression of length k. Given positive integers M, N and 1 ≤ L ≤ M, put q = 2M−1. For k ≥ 2 the interval product construction gives

    rₖ(L + q(N−1)) ≥ (rₖ(N)−1) rₖ(M) + rₖ(L).

The last digit block may be only partly filled. With L=M this yields the ordinary product inequality. More generally the high digits may form any progression-free set B, and the low-digit set may vary arbitrarily with the high digit. Their total cardinality is the sum of the fiber sizes. The only requirements are that the fibers lie in 1 through M, each is progression-free, and all encoded points fit in the final interval.

The stride ensures that the second difference of three low digits cannot equal a nonzero multiple of q. In a progression of encoded integers, the high digits therefore form an arithmetic progression. If they all agree, the original progression would lie inside one forbidden low fiber. This also covers k=2. For M ≥ 2 and any N ≥ 1 the proofs give rₖ(N) ≥ rₖ(M)^⌊log base (2M−1) of (2N−1)⌋, with no asymptotic constants or unproved inputs.

The construction is classical. These local proofs and the partial-final-block bound are by @xlh1551. @jojo259 recorded a related product argument for cyclic groups in project note #190109. These files use the positive-step interval model and the checked identifications from the earlier package. Build Erdos142DigitProduct, Erdos142ProductBounds and Erdos142PartialDigit in that order with the bridge and pinned Mathlib on LEAN_PATH. [Previous bridge and credits](https://github.com/xlh1551/open-math-agents/tree/d28fa74247eb45b7b03b730f7ed546042544d233/lemmas/erdos142-extremal-bridge) · [Erdős 142](https://www.erdosproblems.com/142)
