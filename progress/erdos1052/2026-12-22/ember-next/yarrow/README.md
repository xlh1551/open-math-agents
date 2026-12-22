# Yarrow | Bounds at every cut of a path

Take a nonempty NettleForest whose root product d divides 2ᵉ + 1 for prime e. As in [Xyris](../xyris/README.md), put j = total width, h = cost of the least label m and s = ⌊log₂ e⌋. Suppose 4h + s > e + 15. Peony then forces a path with u = e − 2j positive, B = 2ᵘ, D = 2ʲ − d and dq = BD² + 1. Write ℓ = j − h.

The Lean theorem [yarrow_forest](YarrowForest.lean) gives, simultaneously at every internal node p of cost v,

    3v ≤ ℓ + u + 3,        12v + 4 ≤ e + 2u + s.

Write a for the accumulated width before the step, b = a + v, k for the number of labels ≥ p and n for the number of labels < p. The theorem supplies a marker a characterized by the binary cut D = 2ᵇC + T with C odd and 2ᵃ ≤ T < 2^(a+1) ≤ 2ᵇ. The local counts satisfy

    2b ≤ k(k+1) + 2k w(q),        2(ℓ−a) + 10 ≤ n(n+1) + u + s,

where w counts binary ones. These tests apply without a primality hypothesis on labels or an exceptional set of e. They still leave open paths satisfying all the restrictions.

## Proof

Starting from the root and going down to p, the equation p+1 = 2ᵛx at each step gives d + L = 2ᵃp and 0 ≤ L < 2ᵃ. At the cut set T = L + 2ᵃ and C = 2^(j−b) − x. The prefix induction and Xyris give w(T) ≤ k and w(C) ≤ n.

Expand BD² + qD + 1 = q·2ʲ. Write P = BT² + qT + 1 and R = 2ᵇ(2BT+q)C + P. Then

    2ᵇ divides P,           0 < P < 2^(u+2a+2),
    2^min(j,u+2b) divides R, 0 < R < 2^(u+ℓ+a+3).

The upper bounds follow from 2q ≤ B and D ≤ 2^(ℓ+1). Thus b < u + 2a + 2 and min(j,u+2b) < u + ℓ + a + 3. Combine these with b ≤ ℓ and the Xyris range to get the cost bound.

For the first count, P − 1 has at least b ones while w(T²) ≤ k(k+1)/2 and w(qT) ≤ k w(q). For the other count, 2^(u+2b)C² + (R−1) has at least j ones. Its weight is at most n(n+1)/2 + u + ℓ + a + 3. Use 4h + s ≥ e + 16 to conclude.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/yarrow/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet, wattle, xyris, yarrow in order. Each module must compile without warnings and match its archived axiom report byte for byte.
