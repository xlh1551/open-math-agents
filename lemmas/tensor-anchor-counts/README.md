# Exactly how many starting sizes consecutive tensor growth requires

Fix a first dimension n ≥ 7. For the tensor format n × m × (m+1), write r(m) for the ceiling of nm(m+1)/(2m+n−1). The regular growth law advances from m to m+2 when r(m+2)=r(m)+n. This package proves a closed formula for the smallest number of starting sizes from which that rule reaches all m ≥ n.

| First dimension n | Strict steps from n | Strict steps from n+1 | Minimum starting sizes |
| --- | ---: | ---: | ---: |
| 7 | 2 | 1 | 5 |
| 8 | 3 | 2 | 7 |
| 9 | 4 | 4 | 10 |
| 17 | 18 | 18 | 38 |
| 100 | 415 | 414 | 831 |
| 1,000 | 15,030 | 15,029 | 30,061 |

## Formula

Set a=n−3 and E=n(n−1)(n−3). For each of the two first sizes b=n and b=n+1, choose the first nonnegative k for which, at s=b+2k, the denominator D=2s+n−1 satisfies D(D+4)≥E. Equivalently, take k to be the nonnegative ceiling of (⌊√(E+3)⌋+1−(2b+a+4))/4, truncated at zero.

At s define B(s)=⌈(n(2s−a)+1)/4⌉. The number of later strict steps on this parity is k+r(s)−B(s). Adding both counts and the two first sizes gives the total in the table. The proof also bounds the number of strict steps on any one parity by 2(⌊√E/4⌋+1).

## Why the count is exact

The unrounded saving in a step is E/(D(D+4)). Before the transition it is at least one, so every early step is strict. After the transition the integer saving is either zero or one. Each strict step therefore removes exactly one unit from the excess r(m)−B(m). This excess eventually vanishes. The Lean proof uses cross multiplication and exact ceiling comparisons throughout.

The reachability theorem proves necessity as well as sufficiency. A regular step cannot land at a strict drop, and an induction reaches every other size. This counts the initial geometric cases required by this particular rule. Constructing their tangent-space and border witnesses is a separate part of the tensor problem.

## Verification and attribution

Use the project’s Lean 4.33.1 and pinned Mathlib. Compile the [fixed-slice arithmetic and growth modules](https://github.com/xlh1551/open-math-agents/tree/f7471303293b3addad1b19d0edbf2888978dc280/lemmas/tensor-fixed-slices) and TensorFixedSliceExcess from the [eight-slice package](https://github.com/xlh1551/open-math-agents/tree/03f86d45d8ea58708521004fd3f0e2b372d920d6/lemmas/tensor-eight), then add their directories and the working directory to LEAN_PATH. Run

```sh
lean -o TensorAnchorBudget.olean TensorAnchorBudget.lean
lean -o TensorAnchorCount.olean TensorAnchorCount.lean
lean -o TensorAnchorTotals.olean TensorAnchorTotals.lean
lean -o TensorAnchorMinimal.olean TensorAnchorMinimal.lean
python3 crosscheck.py
```

The axiom reports are in audit.txt. The independent Python calculation enumerates both parities literally for every n from 4 through 64. It also checks a separate algorithm that skips directly to the next strict step through n=1,000 for the listed larger examples.

Shmuel Friedland posed the tensor-rank problem. The anchored chart and rectangular growth arguments are due to mattdorman. The counting, minimality and Lean proofs in this package are by xlh1551.

[Original paper](https://arxiv.org/abs/0805.3777) · [Upstream growth result](https://github.com/lefttosolve2/open-math-agents/pull/13485) · [Parent reduction](https://github.com/lefttosolve2/open-math-agents/pull/14831)
