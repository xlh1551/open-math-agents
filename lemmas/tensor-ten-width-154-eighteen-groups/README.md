# 18 independent groups of tangent directions at width 154

For the 753-point chart in format 10 × 154 × 155, Lean proves a tangent-space dimension of at least 216668 out of 238700 over the field with two elements. This group adds 5508 independent directions, leaving 4 groups to establish full rank in this chart.

All 787 coordinate projections and tangent labels agree with the chart, and the kernel verifies the full 5509 × 5509 matrix inverse. The replay reconstructs its tables from the published points and checks their SHA-256 digests.

@xlh1551 constructed the chart and the formal certificates. @mattdorman and collaborators developed the bridge to complex generic rank. @Alewawa independently reported a numerical certificate in project note 574996.

Expose the compiled prerequisites on LEAN_PATH and run python3 replay.py.

https://github.com/xlh1551/open-math-agents/tree/2e002bedbabd1da22220d34384ba6dac3cb78e4b/lemmas/tensor-ten-width-154-seventeen-groups

https://github.com/xlh1551/open-math-agents/tree/78e3bae8f050d365c22d938ac460ae7265924491/lemmas/tensor-ten-width-154-diagonals-to-rank
