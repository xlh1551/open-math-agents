# Thyme | A stronger bound away from the midpoint

For a proper divisor 1 < d < 2ᵉ + 1 of 2ᵉ + 1, let h ≥ 1 and |d − 2ʲ| · 2ʰ ≤ 2ʲ. Put u = |e − 2j|. The Lean theorem `thyme_bound` gives

    u² < (2e − u)(e + 2 − 4h)

outside the exceptions below. With a = min(j,e − j), c = max(j,e − j), the inequality is equivalent to (4h − 2)(3a + c) < 2a(a + 3c). Its gain over Rose follows from ac(3a + c)² − a²(a + 3c)² = a(c − a)³. The gain vanishes at the midpoint.

* For e = 3v, v ≥ 1, the factor 2ᵛ + 1 at j = v and its cofactor at j = 2v.
* For e = 5v, v ≥ 1, the factor 2ᵛ + 1 at j = v and its cofactor at j = 4v.
* The isolated case (e,j,d,h) = (5,2,3,2).

The extra 5v exception is essential. At h = v, both factors meet the proximity hypothesis, but the test becomes 9v² < 7v(v + 2), which fails for every v ≥ 7. See `thyme_sharp`.

## The reverse congruence

Use the signed recurrence in the Rose proof. In a = nu + w, 0 ≤ w < u, let x,y be the terminal coordinates and z = (qx − y)/2ʷ. In addition to the norm and size bounds, ThymeReverse retains qⁿy ≡ −1 modulo 2ᵘ through each step. Set r = u − w, m = min(w,r), T = (1 + xz)/2ᵐ. The norm gives a positive integer T. Write G = e + 2 − 4h, V = 2e − u. The strict bounds |x| < 2^A, |z| < 2^B give T < 2^L where

    4A + u = 2w + (2n + 1)G + 2
    4B + 2w = u + (2n + 3)G + 2
    L = A + B − m = (n + 1)G + 1 − m.

For 2w < u, put k = min(w,u − 2w). Modulo 2ᵏ one has qT x² ≡ 1 and q^(n+1)x ≡ −1. Taking powers gives T^(n+1)(−x)^(2n+1) ≡ 1. Unless T = 1 and x = −1, the difference from one has absolute value at least 2ᵏ, giving k < (n + 1)L + (2n + 1)A.

For 3r < u, the corresponding result is T^(n+1)z^(2n+3) ≡ 1 modulo 2ʳ, giving r < (n + 1)L + (2n + 3)B outside the unit case. ThymeUnits excludes the units in both outer regions by lifting the reverse congruence one bit. The remaining left unit case when n = 0 forces u = 3w and the lower factor 2ʷ + 1, accounting for e = 5w.

ThymeOuter and ThymeRegion combine these estimates. The region 4w ≤ u uses only A > 0. In the middle where u ≤ 3m, the bound m ≤ (n + 1)G suffices except for n = 0 with 2w < u. There the left congruence gives 5u ≤ 5G + 2 + 6w. The two outer regions use the strict exponent bounds above. On the right the cases B = 1 and (n,B,L) = (0,2,1) also use the unrounded bound 2ʳ ≤ 1 + T^(n+1)|z|^(2n+3). ThymeWidth through ThymeBound apply the result to both orientations, the midpoint and the small cases.

The result improves the estimate for the local divisor problem. A logarithmic loss near the midpoint and the original Erdős 1052 problem remain open.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/thyme/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, acacia, rose, thyme in order. Each module must compile without warnings and match its archived axiom report byte for byte.
