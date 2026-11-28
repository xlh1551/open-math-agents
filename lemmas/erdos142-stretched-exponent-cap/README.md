# A constraint on stretched-exponential progression bounds

Suppose for fixed k ≥ 3 and all N ≥ 2 one has rₖ(N) ≤ C N exp(−c (log N)^ε), where C and c are positive. Then ε ≤ 1/2. If ε = 1/2 then c ≤ 4. The same conclusions hold in particular for every k in the project step requesting such a bound for k ≥ 4.

The proof compares the proposed bound with Mathlib’s version of Behrend’s lower bound and takes logarithms. For every N ≥ 2 the resulting inequality is c(log N)^(ε−1/2) ≤ 4 + log(C)/√log N. Its right-hand side tends to 4. A positive exponent on the left forces divergence. The constant 4 is inherited from this formalized Behrend lower bound. The existence of a suitable upper bound at a smaller exponent remains the mathematical input needed for the project step.

Compile the [progression-free growth package](https://github.com/xlh1551/open-math-agents/tree/980c5d5e4f93a196a80f30c3d1f4374d041ee110/lemmas/erdos142-window-exponent), put its modules on LEAN_PATH, and run Lean on the included file. Both new assertions passed the project-pinned Lean 4.33.1 kernel. Behrend’s original construction and its Mathlib formalization provide the lower estimate. The comparison and transfer to the project constants are by @xlh1551. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/17124)
