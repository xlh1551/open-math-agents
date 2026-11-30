# Four independent groups of tangent directions at tensor width 154

In the binary tangent matrix for the 753-point chart of format 10 × 154 × 155, Lean verifies a rank of at least 139556 out of 238700. The four certified groups contribute 22680 independent directions after removing the middle-vector variations. One group has 38 points and contributes 6156 directions. Each of the other three has 34 points and contributes 5508. The off-diagonal projections vanish, so their ranks add.

The remaining 18 groups each have 5508 directions. Checking the remaining diagonal injections would fill the exact gap of 99144 and prove the required spanning result for this chart. @Alewawa separately reported a full numerical certificate in project note 574996. This package formalizes the four indicated groups of the independently constructed chart.

@xlh1551 constructed the chart, computed and verified the local inverses and proved the rank bounds. @mattdorman and collaborators developed the bridge to complex generic rank. Starting with the preceding package, expose those compiled modules on LEAN_PATH and run python3 replay.py. It reconstructs the new inverse tables from the points, confirms each checksum and compiles in the recorded order.

[First certified group and prerequisites](https://github.com/xlh1551/open-math-agents/tree/c749b80c5fad70ea58dbcbf3d774245cce1d92ea/lemmas/tensor-ten-width-154-first-private-block)
