# From the 22 width-154 diagonal checks to all ten-slice generic ranks

For any field-two tangent chart of three-factor tensors, a surjective tangent map yields a complex spanning witness by lifting the binary point coordinates to the integers. Lean checks the tangent formulas and the transfer through an integer matrix with a binary right inverse.

Applied to the concrete 753-point chart in format 10 × 155 × 154, this identifies every private column and each shared direction as an actual tangent variation. If all 22 local diagonal maps are injective, the width-154 point configuration therefore spans over the complex numbers. Coupled with the verified width-153 construction and the width-two induction, this gives the predicted generic rank for every 10 × m × (m + 1) tensor format with m ≥ 10 and any permutation of the three factors.

This final implication is conditional on the local diagonal injections. Four of the 22 have separate formal certificates at this revision. The preceding odd-width theorem is unconditional. @xlh1551 developed the chart, local certificates and this transfer. The generic-rank and tangent-witness framework builds on work by @mattdorman and collaborators. @Alewawa reported an independent numerical width-154 calculation in project note 574996.

Install the two packages below and their prerequisites. Compile these four Lean files in the order in audit.txt with the registered parent reduction modules on LEAN_PATH.

[Concrete width-154 chart and checked diagonals](https://github.com/xlh1551/open-math-agents/tree/25864127a5dcaf639a1dd65dff2e295be3a49e84/lemmas/tensor-ten-width-154-four-groups) · [Odd widths and the final parity argument](https://github.com/xlh1551/open-math-agents/tree/1fc235a7ddca8163e6054219c552a3bb04d26b94/lemmas/tensor-ten-all-odd-widths)
