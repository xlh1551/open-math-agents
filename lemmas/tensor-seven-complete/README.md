# Exact seven-slice tangent-space threshold

For every m≥7 the minimum number of rank-one points whose tangent spaces span the complex tensors of format 7 × m × (m+1) equals the ceiling of 7m(m+1)/(2m+6). The last odd starting size is m=39. Its 130 selected points have a 10,920-square tangent minor that is invertible modulo 3. A separate 1,134-row border certificate modulo 31 extends this starting size to all larger odd sizes.

SevenAllSizes.lean combines the five starting cases with their five borders. The earlier package supplies the four cases covering every even m and all m<39. TensorSevenThreshold supplies the matching dimension lower bound.

## Reproduce

Use the project's pinned Lean 4.33.1 Mathlib, Python 3 with NumPy, and a C++20 compiler. First compile the linked seven-slice seed and even-size packages and their six-slice dependencies. Set TENSOR_LIBS to the colon-separated directories holding their compiled Lean modules. From the pinned Mathlib directory, run

    python3 /path/to/tensor-seven-complete/prepare.py
    lake env python3 /path/to/tensor-seven-complete/check.py

The preparation step recovers the ternary inverse from the selected minor and verifies every identity row in independent arithmetic. It also rebuilds the border data and checks the SHA-256 of every Lean input. The small row proofs are stored verbatim in lean-inputs.zip. The two largest tables are regenerated from the published coordinates. The final Lean declarations and axiom reports are included.

Friedland posed the generic rank problem. Mattdorman supplied the rectangular growth and crossing arguments and the consecutive-format reduction. The explicit configurations, modular checks, parity arithmetic and threshold proof here are by xlh1551.

[Original paper](https://arxiv.org/abs/0805.3777) · [Six-slice dependencies](https://github.com/xlh1551/open-math-agents/tree/0db12eb16b29ff9584b86b2c1f7b963966855a29/lemmas/tensor-six-growth) · [Seven-slice seeds](https://github.com/xlh1551/open-math-agents/tree/1d27e68a15ef6aee5875f3dee97d53ae91ceb453/lemmas/tensor-seven-seeds) · [Even-size proof](https://github.com/xlh1551/open-math-agents/tree/82d512483f664e998fbdfa306d3d1952d9f82cdf/lemmas/tensor-seven-even)

## The registered anchored chart

SevenAllCharts.lean transfers the exact threshold to the anchored chart of the project's H4. To reproduce this last step, include the compiled TensorChartThreshold module from the [chart package](https://github.com/xlh1551/open-math-agents/tree/36e2f8b5d1a553e8387057560e89bfb28cc8985f/lemmas/tensor-certified-charts) on TENSOR_LIBS and run the same check.py with SevenAllCharts as its argument. The chart theorem uses the same three standard axioms.
