# Two possible thresholds for seven-slice tensors

For every complex tensor format 7 × m × (m+1), with m ≥ 7, let r be the ceiling of 7m(m+1)/(2m+6). Lean proves that the tangent spaces at k rank-one points can span the tensor space exactly for k ≥ r, or exactly for k ≥ r+1. In particular, in format 7 × 39 × 40 the least count is either 130 or 131.

For all even m and all m below 39, the earlier proof already establishes attainment at r. For the remaining odd m the checked 7 × 11 × 12 configuration starts with 33 points. Applying width-two growth fourteen times reaches m=39 with 131 points. Each further growth step increases both this upper bound and the dimension lower bound by seven. Monotonicity then leaves the two possibilities in the theorem.

The problem is due to Shmuel Friedland. The rectangular growth argument and boundary-crossing theorem are due to mattdorman. The seven-slice certificates and threshold proof are by xlh1551.

Use Lean 4.33.1 and the previously checked modules from the [even-size package](https://github.com/xlh1551/open-math-agents/tree/82d512483f664e998fbdfa306d3d1952d9f82cdf/lemmas/tensor-seven-even). With these dependencies on LEAN_PATH, run

```sh
lean -o SevenOnePointGap.olean SevenOnePointGap.lean
lean -o SevenTwoPossibleMinima.olean SevenTwoPossibleMinima.lean
```

The three axiom reports are in audit.txt. This package is a partial result on the larger tensor conjecture.
