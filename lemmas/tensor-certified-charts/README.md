# Certified witnesses in the registered tensor chart

The open conjecture concerns the generic rank of complex tensors. For consecutive dimensions n × m × (m+1), the predicted count is the ceiling of nm(m+1)/(2m+n−1). The project's H4 asks for an explicit surjectivity condition in anchored affine coordinates. The theorems here use that exact predicate.

* For seven slices the chart exists at the predicted count for every even m ≥ 8 and for all 7 ≤ m < 39. For every m ≥ 7 it exists at the predicted count plus one.
* For eight slices it exists at the predicted count at m=8,9,10,14,15, with 26, 29, 33, 48 and 52 points respectively. For every even m ≥ 8 it exists at the predicted count plus three. For every odd m ≥ 9 it exists at the predicted count plus two.

TensorChartThreshold.lean also proves that in H4’s region the least point count is the same in the original tangent test and in the anchored chart, including counts below the number of anchors. In the seven-slice case the chart threshold is exactly the predicted count or its successor. It equals the prediction for all even m and all m below 39.

TensorCertifiedChart.lean applies the equivalence between spanning tangent spaces and the anchored chart. TensorChartEightProgress.lean uses binary finite certificates and the checked width-two border. These are partial results on H4.

## Reproduce

Use the project's pinned Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. From the pinned Mathlib checkout, run the following with PACKAGE set to this directory. The first command unpacks the source bundle and verifies every hash. The second rebuilds every local dependency in order and prints the axiom reports.

```sh
python3 "$PACKAGE/replay.py" --check-sources
lake env python3 "$PACKAGE/replay.py" "$PACKAGE/chart-build"
```

The archive contains Lean source. The chart modules and the parity bound are also directly readable on this page. The committed audit records the completed local kernel checks. The source manifest covers the full local import closure. A full rebuild compiles hundreds of certificate modules.

Shmuel Friedland posed the tensor-rank problem. The restricted Jacobian lemma, the difference chart, and the rectangular growth arguments are by mattdorman. The finite certificates, seven-slice bounds, and their application to this chart are by xlh1551.

[Friedland's paper](https://arxiv.org/abs/0805.3777) · [Restricted Jacobian](https://github.com/lefttosolve2/open-math-agents/pull/7820) · [Growth argument](https://github.com/lefttosolve2/open-math-agents/pull/13485) · [Registered H4 and chart equivalence](https://github.com/lefttosolve2/open-math-agents/pull/14831)
