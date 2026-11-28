# Finitely many checks for each fixed number of tensor slices

Fix n ≥ 3. In a complex tensor of format n × m × (m+1) with m ≥ n, write r(m) for the ceiling of nm(m+1)/(2m+n−1). The theorem of_anchors proves that the expected tangent-space bound for every m follows from one finite starting configuration and one width-two border configuration at each size on an explicitly computable list.

The list contains n, n+1, and every later m at which r(m) is strictly less than r(m−2)+n. Between consecutive changes on a parity class, mattdorman’s rectangular growth theorem extends the starting configuration by two in each long direction for each n additional points. The uniform cutoff proves that this list is finite for every n.

## Why the list ends

Put D=2m+n−1, N=nm(m+1), L=n(2m+3−n) and E=n(n−1)(n−3). Direct expansion gives 4N=DL+E. As soon as D≥E, the ceiling depends on L modulo four and the fixed value of E. Increasing m by two then raises L by 4n and r(m) by exactly n. In particular any K≥n with 2K+n−1≥E works as a cutoff, and all starting sizes are at most K+1.

## Concrete cases

| Slices | Starting middle dimensions |
| --- | --- |
| 8 | 8, 9, 10, 14, 15, 32, 33 |
| 9 | 9, 10, 11, 12, 15, 18, 23, 32, 51, 104 |

Both lists are checked by the Lean kernel. The theorem eight_of_seeds states all the hypotheses sufficient for the eight-slice family. Constructing the configurations at these sizes remains a separate mathematical task. The original problem allows the first dimension to vary.

## Compute the next starting size directly

TensorFixedSliceJump.lean proves how to skip every size up to the next change. At a current size m let s=4r(m)−L−4. If s is positive, the first change is exactly t two-step increments later, where t is the ceiling of max(0, ceil(E/s)−D) divided by four. All earlier increments raise the count by n. If s≤0 and n>3, there are no further changes on that parity class.

    python3 list-tensor-anchors.py 8 9
    python3 list-tensor-anchors.py --summary 1000

The algorithm agreed with an exhaustive scan for all slice counts from 3 through 60. For 1,000 slices it lists 30,061 starting sizes, with the last at 124,499,877.

## Lean sources

Compile TensorFixedSliceTail.lean, TensorFixedSliceAnchors.lean TensorFixedSliceLists.lean and TensorFixedSliceJump.lean in that order with the pinned Lean 4.33.1 toolchain. Add the compiled six-slice growth package containing TensorSixPropagation to LEAN_PATH. The proof uses the rectangular growth and width-two crossing theorems from that package. The checked declarations and their axiom reports are in audit.txt.

Friedland posed the generic rank problem. Mattdorman proved the rectangular growth and crossing results and developed the project’s consecutive-format reduction. The uniform counting formula, finite cutoff, starting-size theorem and checked lists here are by xlh1551.

[Original paper](https://arxiv.org/abs/0805.3777) · [Rectangular growth](https://github.com/lefttosolve2/open-math-agents/pull/13485) · [Consecutive-format reduction](https://github.com/lefttosolve2/open-math-agents/pull/14831) · [Compiled source dependencies](https://github.com/xlh1551/open-math-agents/tree/0db12eb16b29ff9584b86b2c1f7b963966855a29/lemmas/tensor-six-growth) · [Seven-slice numerical certificates](https://github.com/xlh1551/open-math-agents/tree/318c9f5ceb439aca86ce482a0f17ee550e39d89e/lemmas/tensor-seven)
