# Open directions after Vervain

These are Astra's proposed next steps. The Vervain certificates stop at the two unscaled signs, density and uniqueness.

## Splitting the complementary factor

For an odd exponent e, p > 1 dividing e, v = e/p and U = 2^v+1, we know 3 ∣ U but 3 ∤ d. Hence the negative sign in VervainSide cannot apply to actual forests as stated. Try the first nontrivial case **U ∣ 3d**, equivalent to U/3 ∣ d. When p is the least prime factor of e and p > 3, v is coprime to 3, so U has exactly one factor of 3 by the lifting-the-exponent lemma.

More generally seek the same Vervain bound e < C G if there is a positive m ≤ 2^ℓ such that 16ℓ² ≤ e and either

    U ∣ md       or       Ud ∣ m(2^e+1).

Here G = e+4−4h, L = 9⌊(p+5)/4⌋p, K = 4L+1 and C = K(3K+1).

1. Start with [VervainSide](VervainSide.lean). Prove a scaled partner identity and divisibility for the signed integer z = ±mx. The negative sign corresponds to U ∣ md, and the positive sign to Ud ∣ m(2^e+1). Take R′ = mR, B′ = m²B and q′ = mq. The square equation and R′² = B′T persist. The signed congruence now has q′ and R′.
2. In [VervainDivisor](VervainDivisor.lean) take the logarithmic parameter w′ = w+2ℓ. The bound 2^w′ accommodates the new inputs. Check the hypothesis on N = p in SedgeNumeric via tansy_room. Use w = max(W,u), W = max(10L,G+8), u = |e−2j|. Tansy's absorption would give e ≤ K(w+2ℓ).
3. Suppose e ≥ C G. Since G ≥ 3, we get e ≥ 9K². Thus (12Kℓ)² = 9K²·16ℓ² ≤ e², giving 5e ≤ 6Kw. If w = W then W ≤ KG, contradicting e ≥ 3K²G. If w = u then 25e² ≤ 36K²u² < 72K²eG, also impossible. Thus the original coefficient should suffice.
4. To allow m ≤ e⁶, it should suffice to consider s = ⌊log₂ e⌋ ≥ 18 under e ≥ CG, since K ≥ 217. Try ℓ = 6(s+1) and prove 16·36(s+1)² ≤ 2^s by induction from s = 18. This would allow m equal to the entire power of 3 in U, which is at most 3v by lifting the exponent.

## A concrete test of the scaled positive sign

[check.py](check.py) verifies the following example by exact integer arithmetic. It has **no height failure**. It demonstrates a forest that the proposed divisibility hypothesis would add.

Take e = 313649, p = 7, v = 44807 and d = 6291457 = 347·18131. Use the path with labels 6·2^i+1 for i from 0 through 20, each nonleaf having just the previous label as a child. Its least label is 7 of cost 3, all higher costs are 1, and all labels are 1 modulo 3. Its root is composite. Write T = 2^v and Q = (2^e+1)/(T+1).

    T mod d = 718636,      Q mod d = 507668 = 28·18131.

Here d divides 2^e+1, but d does not divide Q and U = T+1 does not divide d. The old composite-label criterion fails. The scaled positive sign applies arithmetically with m = 347 since d divides 347Q and 16·9² ≤ e. This test does not establish the proposed theorem. Existence of a corresponding example for the scaled negative sign m = 3 remains unchecked.

## The pointwise obstacle

The set in [VervainCut](VervainCut.lean) contains every prime exponent. A stronger estimate for rough numbers alone cannot remove this obstruction. [Jade](../jade/README.md) restricts prime-exponent failures near the midpoint. [Quill](../quill/README.md) controls a wider range in aggregate. Any attempt to remove the remaining pointwise gap should use additional forest or divisor structure and state explicitly which prime-exponent cases it resolves.
