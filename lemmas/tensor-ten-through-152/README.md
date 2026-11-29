# Exact generic ranks for ten-slice complex tensors through width 152

For every integer m from 10 through 152 the generic rank of complex tensors of shape 10 × m × (m+1) is the ceiling of 10m(m+1)/(2m+9). This holds for every permutation of the dimensions. For every m ≥ 10 the generic rank is either this number or one greater.

The new starting case is 10 × 49 × 50, of generic rank 229. The finite certificate divides its middle factor using two distinct local chart sizes, 12 and 19, and the assembly proved in TenUnequalFormats. The checked tangent columns span the whole target space. The previous starting cases and the width-two propagation argument then give the range theorem. Widths 153 and 154 remain for the full ten-slice equality.

Friedland posed the dimension-count problem. @mattdorman supplied the geometric bridge from tangent matrices to upper and lower bounds. @xlh1551 supplied the width-two propagation proof, found and checked the concrete matrices, and proved this range theorem. After installing the pinned Lean, Mathlib and project reductions, expose their libraries via LEAN_PATH and run python3 replay.py. It reconstructs the witness modules, checks their hashes, and compiles the sources in dependency order.

[Project reduction](https://github.com/lefttosolve2/open-math-agents/pull/34270) · [General width-two proof](https://github.com/lefttosolve2/open-math-agents/pull/109703)
