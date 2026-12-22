# Aralia | Both extremes of the node count

For any nonempty [NettleForest](../nettle/NettleForest.lean) with root product d dividing 2ᵉ + 1 for prime e, put N = number of nodes, j = total width, h = cost of the least label and s = ⌊log₂ e⌋. The theorem [aralia_height](AraliaForest.lean) proves

    4h + s ≤ e + 15

whenever **either** 9N² ≤ 4e **or** 32s(j−h+2−N)² ≤ e. Subtractions use natural numbers. No primeness assumption on labels or exceptional set of exponents is needed. The first test comes from [Xyris](../xyris/README.md). The second covers a different case where the path has many nodes relative to the available width. Intermediate node counts can still pass both necessary tests for failure.

## Counting the complementary digits

Write w for the number of binary ones. Failure forces a single path. Put u = e−2j, D = 2ʲ−d, J = j−h+1, R = 2ᴶ−D, f = u+2J−j, and r = w(R). The theorem aralia_forest gives

    N + r = J + 1,       J ≤ 2f + 3 + (f+3)r + 2r².

For the equality, a path step p+1 = 2ᵛx gives w(p−1)+1 = v+w(x−1). Summing telescopes to w(d−1)+N = j. The J low bits of d−1 are R−1, and the higher j−J bits are ones. Since R is odd, w(R−1) = r−1.

For the inequality, the case J ≤ 2f + 3 is immediate. Otherwise set M = J−f−1. Peony gives B = 2ᵘ, BD²+qD+1 = q·2ʲ and 2q ≤ B. Expanding in R shows that δ = (qD+1)/B is an integer with 0 < δ ≤ 2^(J+1) and

    R² + δ ≡ 2^(J+1) R   modulo 2^(J+1+M).

### A bit in each required interval

For 1 ≤ c ≤ J, let T = R mod 2ᶜ and a = ⌊log₂ T⌋. Then D+T is a multiple of 2ᶜ and at most 2ᴶ. The positive quantity BT(2D+T)−qD−1 is divisible by 2^min(j,u+2c) and less than 2^(u+J+a+2). Hence

    J−c < J−a ≤ max(f+1, 2(J−c)+1).

Taking c = M shows that the even integer P = (R mod 2ᴹ)−1 has log base two at least J−2f−3. For any gap a < b ≤ J with b−a ≥ f+4, take c = J−⌊(b−a−3)/2⌋. The same bound locates a set bit y = J−t of R with a+t+2 ≤ b and b−a ≤ 2(t+1).

### Paying for gaps with ones in a square

AraliaRecover inductively constructs S ≤ RP and U with

    S + 2^(J+1) U = 2^(J+1) P,
    w(RP−S) ≤ r w(P),       ⌊log₂ P⌋ ≤ (f+3)w(P) + 2w(U).

Peel off the top bit b of P, and let a be the next position, using zero at the end. For a short gap add 2ᵇ to U. For a long gap subtract the selected product term 2^(b+y) by adding it to S. The matching contribution to U is 2^(b−t−1)(2^(t+1)−1), a block of t+1 ones lying strictly above a. The remaining product gains at most r ones in either case.

The square congruence now gives R²−S modulo 2^(J+1+M) exactly as 2^(J+1)U + (2^(J+1)−δ). Thus w(U) ≤ w(R²−S). Decompose R²−S = R(R−P)+(RP−S). Since w(R−P)+w(P)=r, subadditivity gives w(R²−S) ≤ r². This proves the raw inequality. AraliaScale applies u² < (2e−u)(s−10), 32u < e and the height failure to get e < 32s r².

## Scope of the archive

The included [Wattle](../wattle/README.md) estimate controls a band of widths outside an exceptional set for prime-labelled forests. [Yarrow](../yarrow/README.md) and [Zinnia](../zinnia/README.md) give pointwise bounds on individual steps. The included proofs are standalone results for abstract forests. The passage from the original problem to this interface and the remaining height cases require further work.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/aralia/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet, wattle, xyris, yarrow, zinnia, aralia in order. Each module must compile without warnings and match its archived axiom report byte for byte.
