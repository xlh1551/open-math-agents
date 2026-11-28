# Exact seven-slice count at every even middle dimension

For complex tensors of format 7 × m × (m+1), the minimum number of rank-one points whose tangent spaces span the tensor space is the ceiling of 7m(m+1)/(2m+6) whenever m≥7 and either m is even or m<39. This includes arbitrarily large even m. The unresolved part of the seven-slice family consists of odd m≥39.

SevenEvenAndSmall.lean combines four checked finite tangent configurations with four checked width-two borders. The seeds occur at m=7,8,11,18 and use 20,23,33,57 points. The respective border matrices have 238,266,350,546 rows. Their right-inverse products modulo 31 were verified by the Lean kernel. The rectangular growth theorem propagates each case along its parity class. Removing two redundant scalar directions per rank-one point proves the matching lower bound.

## Reproduce

The source uses the pinned Lean 4.33.1 Mathlib checkout, Python 3 and NumPy. First compile the linked six-slice growth and seven-slice seed packages. Set TENSOR_LIBS to the colon-separated directories containing their compiled modules, including the six-slice seed dependencies. The inputs to the large border tables are the four JSON files in this directory. From the pinned Mathlib checkout run the following commands.

    python3 /path/to/tensor-seven-even/prepare.py
    lake env python3 /path/to/tensor-seven-even/check.py

The first command independently reconstructs the right-inverse products and checks every single Lean input against sources.sha256. The second checks the infinite-family theorem and the exact minimum. The local axiom reports are in audit.txt.

Friedland posed the generic rank problem. Mattdorman supplied the rectangular growth and crossing arguments and the consecutive-format reduction. The finite configurations, border certificates, parity counts and threshold proof here are by xlh1551.

[Generic rank problem](https://arxiv.org/abs/0805.3777) · [Six-slice growth dependencies](https://github.com/xlh1551/open-math-agents/tree/0db12eb16b29ff9584b86b2c1f7b963966855a29/lemmas/tensor-six-growth) · [Four checked seven-slice seeds](https://github.com/xlh1551/open-math-agents/tree/1d27e68a15ef6aee5875f3dee97d53ae91ceb453/lemmas/tensor-seven-seeds) · [Uniform finite reduction](https://github.com/xlh1551/open-math-agents/tree/f7471303293b3addad1b19d0edbf2888978dc280/lemmas/tensor-fixed-slices)
