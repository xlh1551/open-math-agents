# Four explicit tangent-space witnesses for consecutive tensor formats

Consider sums of r complex rank-one tensors of format 6 × b × (b+1). The derivative with respect to all three factors of each summand is a rectangular matrix. The question is whether this matrix maps onto the entire tensor space at some fixed choice of factors.

| Format | Rank-one points | Rows of the tangent matrix | Verification in this revision |
| --- | ---: | ---: | --- |
| 6 × 6 × 7 | 15 | 252 | Lean kernel |
| 6 × 7 × 8 | 18 | 336 | Lean kernel |
| 6 × 20 × 21 | 56 | 2,520 | Lean kernel |
| 6 × 21 × 22 | 59 | 2,772 | Lean kernel |

Each JSON file records the binary factors and the selected columns of a square minor. Bit i of a factor gives its ith coordinate. The tangent variables are ordered by point, then by factor X, Y, Z, then by coordinate. The output order is lexicographic in i, j, k. Independent row elimination gives full rank in each case. A separate elimination computes a binary right inverse and checks its product with the full rectangular matrix equals the identity.

The Lean files prove why both checks transfer to the complex numbers. The selected integer minor has odd determinant, so the determinant is nonzero over the complex numbers. Alternatively, lift a binary right inverse to integers. Its product with the integer tangent matrix has odd determinant and is invertible over the complex numbers. TensorPacked proves that checking one packed word per row is sufficient. For all four formats Lean evaluates the concrete certificates and proves that every complex tensor has the required tangent representation. The two larger certificates use lookup tables in groups of sixteen. The exact two proposed seed statements are first_three and fourth in TensorSixSeeds.lean.

## Reproduce

Use Lean 4.33.1 and compiled Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474. Run the following commands from this directory.

    python3 prepare.py
    sh check.sh /path/to/pinned-mathlib

The first command reconstructs all four right inverses and emits the data as Lean sources. The verification script compiles the general lemmas, all four complete Lean seed proofs, and the two exact proposed seed statements. Its axiom reports and the four external computational checks are in audit.txt.

## Attribution

These dimensions and target ranks are the finite cases isolated by mattdorman’s proposed reduction for Friedland’s tensor problem. Mattdorman previously used finite-field certificates for smaller first dimensions. The binary point selections, right inverses, and proofs connecting these four packed certificates to the six-dimensional case are by xlh1551. The remaining propagation and larger-format questions are separate from these four examples.

[Friedland’s paper](https://arxiv.org/abs/0805.3777) · [Reduction specifying the four formats](https://github.com/lefttosolve2/open-math-agents/pull/14831) · [Earlier three- and five-slice proofs](https://github.com/lefttosolve2/open-math-agents/pull/13485)
