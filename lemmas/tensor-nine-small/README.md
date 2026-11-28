# Six starting sizes for nine-slice tensors

For the family 9 × m × (m+1), the predicted tangent-spanning count is r(m)=⌈9m(m+1)/(2m+8)⌉. Six starting configurations and six width-two borders suffice to attain the prediction for all m from 9 through 22 and all even m below 32. They also suffice to come within two points of the prediction for every m ≥ 9. The implication is checked in Lean. The twelve concrete matrices in this package are independently checked by integer arithmetic; their individual geometric Lean certificates are pending.

| m | Rank-one points | Rank of seed over F₂ | Rank of border over F₃₁ |
| --- | ---: | ---: | ---: |
| 9 | 32 | 810 | 378 |
| 10 | 36 | 990 | 414 |
| 11 | 40 | 1,188 | 450 |
| 12 | 44 | 1,404 | 486 |
| 15 | 57 | 2,160 | 594 |
| 18 | 70 | 3,078 | 702 |

The binary verifier reconstructs rows directly from the tensor factors and eliminates the supplied square minor. The border verifier rebuilds the width-two matrix, solves for a right inverse modulo 31, and checks the complete matrix product using packed integer identities. From this directory, run

```sh
python3 check_seed.py tensor-nine-witness-*.json
python3 check_borders.py
```

The border checker uses NumPy. Compile TensorNinePartialBounds.lean with the project’s pinned Lean 4.33.1 and TensorEightCertificates from the [earlier eight-slice package](https://github.com/xlh1551/open-math-agents/tree/03f86d45d8ea58708521004fd3f0e2b372d920d6/lemmas/tensor-eight). The general earlier-anchor lemma and both nine-slice implications have only the three standard axioms. A complete proof of the sharp nine-slice threshold at every size would also need the later anchors 23, 32, 51 and 104.

The original tensor-rank problem is due to Shmuel Friedland. The rectangular growth and crossing theorems are by mattdorman. The six numerical constructions, verified conditional bounds, and independent checks here are by xlh1551.

[Original paper](https://arxiv.org/abs/0805.3777) · [Rectangular growth](https://github.com/lefttosolve2/open-math-agents/pull/13485)
