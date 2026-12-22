# Zinnia | A second bound on each internal cost

Use the hypotheses and notation of [Yarrow](../yarrow/README.md). For prime e, failure of 4h + s ≤ e + 15 forces, at **each** internal node of cost v,

    20v ≤ e + 14u + s + 4.

See [zinnia_forest and zinnia_height](ZinniaForest.lean). In particular one node violating this bound, with u computed as the truncated difference e − 2j, suffices to prove the height estimate. Combine this with Yarrow's 12v + 4 ≤ e + 2u + s, since each can be stronger at a given scale. Asymptotically u² < (2e−u)(s−10) makes the new leading constant 1/20.

## The second calculation

Fix a cut D = 2ᵇC + T as in Yarrow, b = a+v. If j ≤ u+2b the first bounds already suffice. Otherwise put i = u+b, w = j−u−2b, K = 2ⁱ, L = 2ʷ and X = 2BT+q, with B = 2ᵘ. Then y = (BT²+qT+1)/2ᵇ and z = qL−C² are positive integers satisfying

    XC + y = Kz,       X² + 4B = 4Ky + q²,       C² + z = qL.

Set A = y²+q²z, H = 4Bz. Squaring and eliminating C gives

    A + Kz(Kz+2y) = H + qLX².

Both q and C are odd. Hence X, y, z are odd, making Kz(Kz+2y) an odd multiple of 2K. Substituting for X² makes A + 4BqL and H + q³L congruent modulo 2K but unequal. Therefore

    2K ≤ A + H + (q² + 4B) qL.

When A ≠ H, the first identity also gives min(K,L) ≤ A + H. When A = H, the exact power of two dividing qLX² forces L = 2K. Cancel K and use q² < 4B to get K ≤ 2yz + 8Bq. These alternatives account for exact cancellation.

From Yarrow, y ≤ 2^Y and z ≤ 2^V for Y = u+2a+2−b and V = j−h+a+3−2b. As 2q ≤ B and u ≥ 9, we have 2(q²+4B) ≤ B². ZinniaSize converts the bounds into inequalities on exponents. ZinniaScale combines them with the failure range to bound v. Paths meeting these tests remain unresolved.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/zinnia/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet, wattle, xyris, yarrow, zinnia in order. Each module must compile without warnings and match its archived axiom report byte for byte.
