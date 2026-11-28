# Generic tensor ranks under dimension changes

Restricting the coordinates of a tensor over a ring cannot increase its CP rank. Extending it by zeros preserves its rank exactly. Both statements hold for any number of axes, including empty or zero axes. Over the complex numbers generic rank is monotone when any dimensions grow. This follows by intersecting the larger generic set with the open preimage of the smaller generic set.

For a = 6 or 7 and every m ≥ a, the generic ranks of a × m × m and a × m × (m+2) are within two of the ceiling of the dimension count abc/(a+b+c−2). The nearest larger consecutive format gives the explicit upper bound. For 6 × m × m and m ≥ 20, only 3m−5 and 3m−4 remain possible. For 6 × m × (m+2) and m ≥ 19, only 3m−2 and 3m−1 remain possible. The proofs hold after any permutation of the axes.

For 8 × m × (m+1) with even m ≥ 14, the generic rank is at most 4m−8 and at most one above the dimension count. It equals the dimension count up through even m = 30. The separate certificate at 8 × 32 × 33 gives rank 119. For 9 × (9+2t) × (10+2t) the generic rank is at most 32+9t, within four of the dimension count for all t ≥ 0. The generic rank at 9 × 10 × 11 is 36.

Use Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Build the earlier package and put its modules and their transitive dependencies on LEAN_PATH. Run the included replay.py in that environment. The archive contains all newly required finite-certificate sources in dependency order with SHA-256 hashes.

The dimension count and geometric rank criterion are from @mattdorman’s merged proof. The width-two growth construction is also due to @mattdorman. The coordinate restriction, zero-extension proofs, arithmetic bounds, finite certificates and generic-rank applications here are by @xlh1551. [Earlier generic rank proof package](https://github.com/xlh1551/open-math-agents/tree/2829c9c5bde94573fdc09b557dec19db87651323/lemmas/generic-tensor-families) · [Geometric rank criterion](https://github.com/lefttosolve2/open-math-agents/pull/3300) · [Growth construction](https://github.com/lefttosolve2/open-math-agents/pull/13485)
