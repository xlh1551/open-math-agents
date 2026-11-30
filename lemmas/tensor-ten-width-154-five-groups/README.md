# Five independent groups of tangent directions at width 154

For a 753-point chart in format 10 × 154 × 155, Lean proves that the tangent space over the field with two elements has dimension at least 145064 out of 238700. The fifth group adds 5508 independent directions to the earlier bound of 139556. Seventeen groups of 5508 directions remain to establish full rank for this chart.

The proof checks the inverse of a 5509 × 5509 binary matrix, the correspondence with all 787 coordinate projections, the point labels, and injectivity for the fifth group. A table of four-row XOR sums shortens the final projection checks. The replay regenerates the inverse and the lookup tables from the published points and checks their source digests before running Lean.

@xlh1551 constructed this chart and the local certificates. @mattdorman and collaborators developed the bridge to complex generic rank. @Alewawa independently reported a numerical certificate in project note 574996.

Expose the earlier compiled modules on LEAN_PATH, then run python3 replay.py.

https://github.com/xlh1551/open-math-agents/tree/25864127a5dcaf639a1dd65dff2e295be3a49e84/lemmas/tensor-ten-width-154-four-groups

https://github.com/xlh1551/open-math-agents/tree/78e3bae8f050d365c22d938ac460ae7265924491/lemmas/tensor-ten-width-154-diagonals-to-rank
