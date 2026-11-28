# Seven-slice tangent spaces

For the consecutive complex tensor format 7 × m × (m+1), the predicted number of rank-one points is the ceiling of 7m(m+1)/(2m+6). As m increases by two, the prediction increases by seven except at three changes of regime. A Lean proof reduces all m ≥ 7 to five finite seed statements and five corresponding width-two border statements.

| Middle dimension | Points | Ambient dimension | Seed field | Border rank modulo 31 |
| --- | --- | --- | --- | --- |
| 7 | 20 | 392 | F₂ | 238 |
| 8 | 23 | 504 | F₂ | 266 |
| 11 | 33 | 924 | F₂ | 350 |
| 18 | 57 | 2,394 | F₂ | 546 |
| 39 | 130 | 10,920 | F₃ | 1,134 |

The selected square minor at each seed has full rank under an independent row elimination. Each border has an explicitly recomputed right inverse modulo 31. The independent checker multiplies the entire rectangular matrix by that inverse and also verifies the packed integer identities. These computations provide evidence for the ten finite hypotheses. The theorem seven_of_certificates and the two lemmas connecting finite border data to the geometric predicate are checked by Lean.

The 7 × 39 × 40 case is dimension-perfect. In the first factor F₂ has 127 nonzero seven-vectors for 130 points. Using F₃ provides enough directions. The large minor was selected by column elimination and independently verified by row elimination, using separate bit representations and opposite pivot orders.

## Reproduce the computations

Use Python 3, NumPy, and a C++20 compiler. Run these commands from this directory.

    python3 verify-tensor-seeds.py tensor-seven-witness-{7,8,11,18}.json
    c++ -std=c++20 -O3 check-seven-ternary-rows.cpp -o check-seven-ternary-rows
    python3 recheck-seven-ternary.py 39
    python3 verify-seven-borders.py

To compile the conditional results, first build the six-slice growth package and add its module directory and the seed package to LEAN_PATH. Use the same pinned Lean 4.33.1 and Mathlib. Compile TensorFixedBorderGeometry.lean, then TensorFixedBorderRect.lean. TensorSevenGrowth.lean imports TensorSixPropagation from the six-slice package.

Friedland posed the generic rank problem. Mattdorman proved the rectangular growth and crossing theorems and devised the project reductions. The seven-slice arithmetic, explicit witnesses and independent checks here are by xlh1551.

[Six-slice Lean proofs and growth machinery](https://github.com/xlh1551/open-math-agents/tree/0db12eb16b29ff9584b86b2c1f7b963966855a29/lemmas/tensor-six-growth) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/14831) · [Friedland’s paper](https://arxiv.org/abs/0805.3777)
