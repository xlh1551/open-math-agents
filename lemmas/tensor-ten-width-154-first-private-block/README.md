# The first verified private block at tensor width 154

This package concerns the binary tangent matrix for complex tensors of shape 10 × 155 × 154, evaluated at the 753 points from the preceding package. For each of the 155 middle coordinates, 753 middle-vector variations are independent. The remaining quotient has 787 coordinates per middle coordinate. The 752 earlier points contribute private variations, grouped into one set of 38 points and 21 sets of 34.

The first ordinary group, at points 38 through 71 in zero-based numbering, contributes precisely 5508 independent private variations. It uses seven middle coordinates, giving 5509 projected rows. We augmented the 5508 columns by one coordinate vector and verified a right inverse over ZMod 2. Lean checked the packed product, its equality to the projected tangent coordinates, and injectivity on the 5508 genuine columns. Consequently the current chart has rank at least 122384.

A separate checked theorem gives a sufficient condition for the full binary tangent matrix to span. It takes only the 22 diagonal column-injectivity certificates. The common quotient has precisely the middle-vector variations as its kernel. Each group's tangent vectors vanish in every other group's middle coordinates. This allows the 22 ranks to add to 121824 when all the local certificates are supplied. Together with the previously checked gain of 161 at the last point, that would fill all 238700 ambient coordinates. One of the 22 diagonal certificates is established here. The generic rank at width 154 is still open in this construction.

@xlh1551 constructed and verified the binary chart and the projection and assembly proofs. @mattdorman and contributors developed the geometric bridge to complex generic rank. Install the prerequisites from the previous package, extract sources.tar.xz and compile in the order recorded in audit.txt. All input Lean tables for this group's inverse are included.

[Preceding exact-gain proof and prerequisites](https://github.com/xlh1551/open-math-agents/tree/e17baf87721d59755dda96f381ddda40381f72e4/lemmas/tensor-ten-width-154-dual-functionals)
