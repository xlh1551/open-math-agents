# Eight-slice tensor configurations

For complex tensors of format 8 × m × (m+1), the conjectured minimum number of rank-one points whose tangent spaces span the tensor space is the ceiling of 8m(m+1)/(2m+7). The Lean theorem eight_exact reduces the sharp answer for every m≥8 to seven starting configurations and their seven width-two border certificates. The table records the results of exact, independent matrix computations for all fourteen hypotheses.

| Middle dimension | Rank-one points | Rank of seed minor over F₂ | Rank of border matrix over F₃₁ |
| --- | --- | --- | --- |
| 8 | 26 | 576 | 304 |
| 9 | 29 | 720 | 336 |
| 10 | 33 | 880 | 368 |
| 14 | 48 | 1,680 | 496 |
| 15 | 52 | 1,920 | 528 |
| 32 | 119 | 8,448 | 1,072 |
| 33 | 123 | 8,976 | 1,104 |

The JSON files give the point coordinates and selected columns. Each seed was found by binary column elimination, then verified by independent row elimination of the selected square minor. Each border was found by elimination modulo 31. A separate calculation reconstructed the integer geometric matrix, solved for a right inverse, and checked every entry in its product. Nonsingularity modulo a prime proves nonsingularity over the complex numbers for these integer matrices.

The conditional theorem and the dimension lower bound passed Lean 4.33.1. Lean kernel verification of the individual finite certificates is in progress. The independent computational transcripts and the checked Lean declarations appear in audit.txt.

## Reproduce

Python 3 checks the binary seed certificates. The border checker also uses NumPy. Run the following from this directory.

    python3 verify-tensor-seeds.py tensor-eight-witness-*.json
    python3 verify-eight-borders.py

Compile TensorFixedSliceExcess.lean and TensorEightCertificates.lean, in order, against the pinned Mathlib and the linked fixed-slice sources. TensorFixedSliceExcess also gives the maximum excess of a propagated configuration over the dimension count on a given parity class.

Friedland posed the generic rank question. Mattdorman supplied the rectangular growth and crossing theorems and the consecutive-format reduction. The fixed-slice counting arguments, configurations, certificate checks and bound formalizations in this package are by xlh1551.

[Original paper](https://arxiv.org/abs/0805.3777) · [Growth theorem](https://github.com/lefttosolve2/open-math-agents/pull/13485) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/34270) · [Fixed-slice dependencies](https://github.com/xlh1551/open-math-agents/tree/f7471303293b3addad1b19d0edbf2888978dc280/lemmas/tensor-fixed-slices)
