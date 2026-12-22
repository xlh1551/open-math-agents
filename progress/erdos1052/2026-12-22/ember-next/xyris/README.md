# Xyris | Binary ones force long paths

Let e be prime. Take a nonempty [NettleForest](../nettle/NettleForest.lean) with root product d dividing 2ᵉ + 1. Let N be its number of nodes, j its total width, h the cost of its least node and s = ⌊log₂ e⌋. The theorem [xyris_height](XyrisForest.lean) gives

    9N² ≤ 4e   implies   4h + s ≤ e + 15.

This holds for every such e. The labels may be composite. The stronger alternative xyris_forest says failure forces one leaf, e ≥ 2048, u = e − 2j > 0, 32u < e, u² < (2e − u)(s − 10) and

    e + 32 ≤ 2N(N+1) + 2u + 3s,     1917e + 4096 < 4096N(N+1).

Thus the first inequality asymptotically requires N ≥ (1/√2 − o(1))√e. These are necessary conditions on a possible failure. They leave open the case of long paths.

## Proof

Write w for the number of ones in a binary expansion. XyrisBits proves subadditivity including carries. XyrisSquare uses (2x+1)² = 4(x²+x)+1 to give 2w(n²) ≤ w(n)(w(n)+1). By Peony any failure is a single path with deficit D = 2ʲ − d > 0. A step p+1 = 2ᵛx gives 2ʲ − p = 2ᵛ(2^(j−v) − x)+1. Induction down the path gives w(D) ≤ N.

The quotient q in dq = 2ᵘD² + 1 satisfies

    2ᵘD² + qD = q·2ʲ − 1.

The right side has at least j ones. Hence 2j ≤ N(N+1) + 2w(qD). By Sage and Violet, D·2ʰ ≤ 2·2ʲ and q·2^(2h) < 2^(j+u+3), giving w(qD) + 3h ≤ e+4. Substitution gives the first bound on N. The Ulex inequality gives the restriction on u and forces s ≥ 11. The elementary bound 2048(s−10) ≤ 2ˢ ≤ e then gives 32u < e and the explicit numerical conclusions.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/xyris/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet, wattle, xyris in order. Each module must compile without warnings and match its archived axiom report byte for byte.
