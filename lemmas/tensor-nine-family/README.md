# Generic complex rank of every nine-slice format

For every integer m ≥ 9, the generic CP rank of complex tensors with dimensions 9, m and m+1 equals the ceiling of 9m(m+1)/(2m+8). The conclusion holds after any permutation of the three dimensions. The accompanying theorem also verifies each registered critical chart with first dimension nine.

Friedland posed the general problem. The tangent-chart equivalence, rectangular growth construction and geometric rank bounds are due to @mattdorman. @xlh1551 constructed the witnesses, certified their tangent matrices and assembled the nine-slice result. The ten starting middle dimensions are 9, 10, 11, 12, 15, 18, 23, 32, 51 and 104. From these dimensions the checked growth theorem gives every larger case. At 51, the 217-point configuration has a nonsingular binary minor of size 23,868. At 104, a block construction obtains rank 455.

NineFullFamily.lean gives both conclusions. Sources for the full proof chain are in sources.tar.xz. For its three largest inverse tables, generators.tar.xz includes the certified witnesses, generators and individual page hashes. Each generator reconstructs the exact Lean source from its witness. audit.txt lists the kernel axiom reports and the SHA-256 digests of every local module, including the generated pages.

To replay, expose the project's pinned Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 and compiled OMAReductions imports through PATH and LEAN_PATH. Run python3 replay.py from this directory. It reconstructs the sources, checks their hashes and then invokes Lean in dependency order.

[Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/34270) · [Regular growth theorem](https://github.com/lefttosolve2/open-math-agents/pull/109703)
