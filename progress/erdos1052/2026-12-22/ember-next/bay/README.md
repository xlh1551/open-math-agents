# Bay | Constructing the forest from a balance

For a finite set U of primes congruent to 1 modulo 3 let c(p) be the exponent of 2 in p+1 and j the sum of c over U. Given

    2ʲ ∏(p in U) p = d ∏(p in U) (p+1),

[bay_forest](BayForest.lean) constructs a NettleForest with nodes U, costs c, width j and root product d. The children of p are the prime factors of o(p) = (p+1)/2^c(p). After cancelling 2ʲ the product of all o(p) divides the squarefree product of labels. This gives the required containment, disjointness and expansion. Nettle's balance identity recovers the root product by cancellation.

If d > 1 then U is nonempty. The theorem [bay_decode](BayRead.lean) identifies j with ⌊log₂ d⌋+1 and the cost of the least node with the least odd integer at least j−⌊log₂(2ʲ−d)⌋. These are the decoders used in Cedar. This stage needs only the balance and label conditions.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/bay/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet, wattle, xyris, yarrow, zinnia, aralia, bay in order. Each module must compile without warnings and match its archived axiom report byte for byte.
