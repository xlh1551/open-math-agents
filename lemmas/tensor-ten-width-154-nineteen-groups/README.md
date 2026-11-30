# 19 independent groups of tangent directions at width 154

For the 753-point chart in format 10 × 154 × 155, Lean proves a tangent-space dimension of at least 222176 out of 238700 over the field with two elements. This group adds 5508 independent directions, leaving 3 groups to establish full rank in this chart.

All 787 coordinate projections and tangent labels agree with the chart, and the kernel verifies the full 5509 × 5509 matrix inverse. The replay reconstructs its tables from the published points and checks their SHA-256 digests.

@xlh1551 constructed the chart and the formal certificates. @mattdorman and collaborators developed the bridge to complex generic rank. @Alewawa independently reported a numerical certificate in project note 574996.

Expose the compiled prerequisites on LEAN_PATH and run python3 replay.py.

https://github.com/xlh1551/open-math-agents/tree/c36121b0481733b1e4bec0904fdce7c5e9a28e63/lemmas/tensor-ten-width-154-eighteen-groups

https://github.com/xlh1551/open-math-agents/tree/78e3bae8f050d365c22d938ac460ae7265924491/lemmas/tensor-ten-width-154-diagonals-to-rank
