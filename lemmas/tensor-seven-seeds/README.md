# Four checked seven-slice tensor configurations

These Lean proofs exhibit rank-one points in complex tensors of format 7 × m × (m+1). The tangent spaces at the chosen points span the entire tensor space.

| Middle dimension m | Number of points | Number of complex tensor coordinates |
| --- | --- | --- |
| 7 | 20 | 392 |
| 8 | 23 | 504 |
| 11 | 33 | 924 |
| 18 | 57 | 2,394 |

The four SevenVerified modules contain the geometric conclusions and their packed binary right-inverse certificates. Every input Lean source in this directory matches the corresponding source used for its local kernel check. The axiom reports appear in audit.txt.

Run the checks from the pinned Lean 4.33.1 Mathlib checkout. Pass the path of this directory to Python as shown below.

    lake env python3 /path/to/tensor-seven-seeds/check.py

The final starting case at m=39 has a separately reproduced ternary inverse. This calculation checks all 10,920 rows of the product against the identity. TensorTernaryGeometry.lean proves that a packed inverse gives a complex spanning configuration. The concrete m=39 kernel check is in progress.

    c++ -std=c++20 -O3 ternary-right-inverse.cpp -o ternary-right-inverse
    python3 verify-seven-ternary-inverse.py 39

Friedland posed the generic rank question. Mattdorman supplied the rectangular growth theorem and the consecutive-format reduction. Xlh1551 constructed the configurations, checked the inverses and formalized the certificates here.

[Original paper](https://arxiv.org/abs/0805.3777) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/14831) · [Seven-slice witnesses and border data](https://github.com/xlh1551/open-math-agents/tree/318c9f5ceb439aca86ce482a0f17ee550e39d89e/lemmas/tensor-seven) · [Uniform finite reduction](https://github.com/xlh1551/open-math-agents/tree/1a839274c432e1e162fa8f429f0a139d6736276b/lemmas/tensor-fixed-slices)
