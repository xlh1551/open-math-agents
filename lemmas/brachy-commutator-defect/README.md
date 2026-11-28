# Additive defects for maps that preserve commutators

Let f be a map of associative unital rings that preserves multiplication and the operation x ↦ 1+x. Write [u,v] = uv−vu and D(x,y) = f(x+y)−f(x)−f(y).

The first hypothesis in the project's merged reduction is equivalent to the universal assertion that each such f preserves Lie commutators. One direction evaluates the two free generators at x and y−x. For the converse use [x,x+y]=[x,y].

Assume that a particular f preserves Lie commutators. The checked theorems give, for arbitrary x,y,u,v,

* D(x,y) commutes with f(u).
* D(x,y)[f(u),f(v)] = 0.
* If some image commutator has trivial left annihilator, f is additive on every pair. In a ring without zero divisors, a single noncommuting pair in the image suffices.

The proof uses the identities D(x,1+y)=D(x,y) and D(xt,yt)=D(x,y)f(t). Applying commutator preservation after multiplying both inputs by t and then shifting t to 1+t removes the trailing factor without assuming cancellation.

The hypothesis that f preserves commutators remains open for general maps. The merged H1 is reproduced verbatim in the first module. The eight declarations audited in this package use only the standard Lean axioms listed in audit.txt.

Credit goes to @xlh1551 for the formalization and to Friedrich Wehrung for the underlying problem and the commutator identities in Section 8. Sources are [the merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/30659) and [Wehrung's paper](https://arxiv.org/abs/2405.08364).

Compile BrachyReduction.lean, BrachyLie.lean, then BrachyCentral.lean using Lean 4.33.1 with Mathlib and the compiled modules on LEAN_PATH.
