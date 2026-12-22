# An arithmetic family for the negative sign of Woodruff

This is a supplementary construction, found after [Woodruff](../woodruff/README.md) was packaged. The Lean results in Xenon are independent of it. The derivation below is on paper and [family.py](family.py) checks n from 0 to 100 by integer arithmetic.

Take v = 25+30n, e = 3v and p = 3, the least prime factor. Put T = 2^v, U = T+1, Q = T²−T+1 and d = 331U/3.

## Forest construction

Start at the leaf 127 of cost 7. Each single-parent step of cost c replaces the current root x with 2^c x−1. Three steps of cost 1 give 1009. Repeat the four costs 3,1,1,1 exactly 2+5n times. One such block sends x to 64x−15. In particular it multiplies 21x−5 by 64. Since 21·1009−5 = 331·2⁶, the resulting x satisfies

    21x−5 = 331·2^(v−7).

Join x with a new leaf 7 of cost 3 at a common parent of cost 1, yielding 14x−1. Apply costs 1,3,1,1 to get 896x−103 = 331(2^v+1)/3 = d. Every label is 1 modulo 3 since every cost is odd and the children have that residue. The ancestors strictly increase and the extra leaf lies below all previous labels. The width is j = v+7 and the least cost at the least label is h = 3.

## Divisibility and separation

We have 2^e+1 = UQ. Since 2^30 ≡ 1 modulo 331 and 331 divides 2^50−2^25+1, it divides Q. Also 3 divides U and 9 does not, since v ≡ 1 modulo 6. Thus D = (2^e+1)/d = 3Q/331. Now gcd(U,Q) = gcd(U,3) = 3 by substituting T ≡ −1 modulo U. It follows that gcd(U,D) = 3.

The negative sign U ∣ 3d works, with 16·2² ≤ e. Both unscaled divisibilities fail, and d is composite. The smallest M for which U ∣ MD is U/3. For example n = 2 gives

    e = 255,  v = 85,  d = 4268314093786050739495938841,
    U/3 = 12895208742556044530199211.

Here U/3 exceeds both e⁸ and 2^⌊√(e/16)⌋. Hence no allowed multiplier gives the other sign. The ratio U/3 to each of these two bounds tends to infinity as n increases.

This demonstrates a genuine increase in the class covered by the least-factor hypothesis. All these e are 3 modulo 6 and hence outside the five-prime hypotheses. The height is far below the failure region.
