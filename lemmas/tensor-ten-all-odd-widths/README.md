# Generic rank for ten-slice complex tensors at every odd width

For every odd integer m ≥ 11, the generic rank of complex tensors with dimensions 10 × m × (m+1) is ⌈10m(m+1)/(2m+9)⌉. The theorem holds in all permutations of the three dimensions. The new starting case has dimensions 10 × 153 × 154 and generic rank 748.

The width-153 witness splits one factor into 22 groups of seven coordinates, with 34 points per group. The local spanning test has 10 × 7 × 153 = 10710 rows. Lean checks the chosen binary minor against the actual tangent columns. The integer minor is odd, so the spanning bound transfers to complex tensors. The dimension count gives the matching lower bound. The previously proved width-two growth theorem propagates this starting case to every higher odd width. Earlier starting cases cover the smaller widths.

@xlh1551 constructed and verified this block witness and the width-two propagation argument. @mattdorman and collaborators developed the geometric bridge. @Alewawa independently reported a smaller numerical certificate at width 153 in project note 574274 and a numerical certificate at width 154 in note 574996. This package establishes the odd-width theorem in Lean. The formal proof at width 154 is a separate task.

To replay, install the preceding packages, expose their compiled modules on LEAN_PATH, then run python3 replay.py with the pinned Lean. The witness generator reconstructs all 43 inverse pages from the points and the coordinate choice. Every generated source is checked against the SHA-256 used in the proof.

[Earlier ten-slice rank theorem and prerequisites](https://github.com/xlh1551/open-math-agents/tree/9482cff789b9c6d08875bb849bd5f0c24c1018b7/lemmas/tensor-ten-through-152)
