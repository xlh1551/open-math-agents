# Extending the six-slice tensor result to all larger sizes

For every m ≥ 6, the expected number of rank-one points for the consecutive tensor format 6 × m × (m+1) is the ceiling of 6m(m+1)/(2m+5). The Lean theorem six_consecutive_of_borders reduces tangent spanning at that count to four finite border matrices. It uses the four kernel-checked base configurations and mattdorman’s rectangular growth and crossing theorems. The expected count is 3m−3 for 6 ≤ m < 20 and 3m−4 for m ≥ 20.

The four JSON files give explicit new border configurations over the integers. The matrices have dimensions 180 × 198, 204 × 222, 516 × 530 and 540 × 554. For every configuration the specified square minor is invertible modulo 31. Independent integer matrix multiplication verifies the entire modular right-inverse identity. This supplies finite exact arithmetic evidence for all four hypotheses. The Lean bridge from these particular data to the geometric border hypotheses is in progress.

## Checking the finite arithmetic

Run the following command with Python 3 and NumPy installed. It independently reconstructs the border action from the factors, computes the selected inverse by modular elimination, and checks the product modulo 31. It also checks every integer identity used to encode an output row as one base-2^26 number.

    python3 check_borders.py

## Checking the Lean results

Build the [four finite tensor cases](https://github.com/xlh1551/open-math-agents/tree/f956a33c0f3628e330bfa9117856acf1293dd021/lemmas/tensor-six-slice) with the same pinned Lean 4.33.1 and Mathlib. Download the [pinned merged growth proof](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/758496483f3e801644950c051c6cfc04a9fc4d1a/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H3.R1.H1.R1.H1.lean), then run

    python3 prepare_growth.py /path/to/merged-growth-proof.lean
    sh check.sh /path/to/pinned-mathlib /path/to/built-tensor-six-slice

The preparation script verifies the original SHA-256 before extracting the growth argument. The local checks use focused imports and classical decidability. TensorRadix proves that one packed integer equality with suitable digit bounds certifies every entry of a modular right inverse. TensorPrimeLift proves that a modular right inverse for an integer-valued nonnegative matrix implies tangent-matrix surjectivity over the complex numbers. The audit lists the exact theorems checked.

The tensor problem is due to Friedland. The finite formats, parity regimes and growth argument are from mattdorman’s work. The four explicit border witnesses, their right-inverse checks and the formal six-slice assembly here are by xlh1551.

[Friedland’s paper](https://arxiv.org/abs/0805.3777) · [Growth theorem](https://github.com/lefttosolve2/open-math-agents/pull/13485) · [Proposed six-slice reduction](https://github.com/lefttosolve2/open-math-agents/pull/14831)
