# Two digit restrictions at the equality endpoint

These are **proof plans** for the case e+1=4h of a failure under the Data and CamelliaFree assumptions. Neither restriction settles this case.

Use [iris_equality](../iris/IrisEdge.lean) and write u=e−2j=2m+1, Q=2^m, B=2Q², a=j−h, X=2^a, D=2^j−d. Work first with m≥4. Iris gives ample room for j≥u+4 and a≥m+13. The path gives Ivy(d−1). By [fern_positive](../fern/FernDecode.lean) and Iris,

    3Q < q,    2q² ≤ 25Q²,    q < B,
    BX² = 2^j Q,    q·2^j = B D² + qD + 1.

Both arguments use the same five-bit exclusion. Check by `decide +kernel` that every w in `ivyWords 8` satisfies w%32<8 or 15≤w%32. Thus for any i, the residue of (d−1)/2^i modulo 32 avoids 8 through 14, by `ivy_words`. All divisions below use integer quotients.

## Trailing zeros

Proposed conclusion for R=v₂(q−1)=v₂(d−1) is **3R≤u+3**. The valuations agree since qd≡1 modulo B and 0<q−1<B. Equivalently take any R≤u with q≡1 modulo 2^R and deduce d≡1 there as well.

Suppose 3R≥u+4, so R≥4. Put y=q−1. Modulo 2^(u+4), `PeonyLower.main` gives qd≡1+B since d²≡1 modulo 16. Now

    q(1+B+y²−y) = 1+B+B y+y³ ≡ 1+B.

Cancel odd q to get d−1≡B+y²−y. Since y≥3Q and 2q²≤25Q², this representative lies in [8Q²,15Q²). The forbidden five bits start at i=2m.

## Shifted squares

Proposed conclusion for every t with 2t≤m is **Q(q−2^t) is not a square**. Suppose instead N²=Q(q−2^t). Set

    Z=2^(a−m−6+t),    D₀=N·2^(a−m).

Then 128≤Z, 64QZ=2^t X and 64Z divides D₀ since 2^(2t) divides N². We have

    QD₀²=(q−2^t) X²,
    BD² + (qD+1) = BD₀² + 64BZX.

The upper bound QD²<qX² gives 1000D<1881X by squaring twice, since 2·1881⁴>25·1000⁴. Thus qD+1≤3BX and D>D₀. Also 2^t≤Q/4 gives 4D₀²≥11X², so 5D₀>8X.

It follows that 17Z<D−D₀<20Z. For the lower bound, (D+D₀)·17Z is less than 63.954 XZ and 46Z>3000 absorbs the error. For the upper bound use 5(D+D₀)>16X. Because 64Z divides both D₀ and 2^j, the quotient (d−1)/Z is 12, 13 or 14 modulo 32. This contradicts the same exclusion.

## Search evidence and gap

An exploratory enumeration for odd 3≤u≤69 used only q≡1 modulo 8, 9B≤2q², 4q²≤25B and the bottom u bits of d−1 from qd≡1 modulo B. Enumerate the possible bottom m+3 bits of d−1 by appending zeros and blocks of four ones, allowing a truncated final block, and invert d modulo 2^(m+3) to recover q. The only survivors had u=33,41,49,57,65 and q=1+113·2^(m−5). For u≥41 these violate the proposed trailing-zero bound. At u=33 the bound is inconclusive, but the next block from d≡q⁻¹+Bq⁻³ modulo B² violates Ivy. This finite observation has no Lean audit. For arbitrary u the cubic term y³ can affect the tested bits when 3R≤u+3. The shifted-square argument also needs an exact square, leaving general q unresolved.

## Priority after Lantana — two nearby prime factors

**Proposed next theorem.** For e=pP with distinct odd primes p<P, put δ=P−p and u=|e−2j|. On either side of the midpoint prove

    2^(u+2δ) ≤ p   implies   4h+⌊log₂ e⌋ ≤ e+15.

Prioritize this over the endpoint restrictions above. It reaches a new family where both prime factors are large, so the window of Lantana is unavailable. The argument uses the existing Kalmia partner congruence twice and needs no digit analysis. This section is a proof design without a Lean audit.

Suppose failure. Choose q and C via [KalmiaSide](../kalmia/KalmiaSide.lean) as in [kalmia_data](../kalmia/KalmiaFactor.lean). Write

    B=2^u,   T=2^δ,   V=(u+3)/2,   X=2^(δ/2+V),   Y=BT².

Then C=1 on the lower side or C=B on the upper side, B≥2, δ≥2 even, T≥4, δ≤T/2, X²=8BT, X≤BT and 8 divides X. By [kalmia_small](../kalmia/KalmiaLimit.lean), 16q²<BpP, hence 4q<BP.

Camellia gives d≡1 modulo both primes. The common congruence is q+2^(e/2+V)≡1+B+C·2^e. Use Fermat and

    e=(p−1)(P+1)+1+δ,     e+δ=(P−1)(p+1)+1,
    e/2=(p−1)((P+1)/2)+δ/2,     e/2+δ/2=(P−1)((p+1)/2).

This yields

    q+X ≡ 1+B+2CT                  modulo p,
    Tq+X ≡ T(1+B)+2C              modulo P.

The first congruence multiplied by PT and the reversed second congruence multiplied by p give

    L = δTq + XPT + 2Cp  ≡  R = δT(1+B) + 2CPT² + pX    modulo pP.

In naturals lift each product congruence to modulus pP, add and cancel the common term pT(q+1+B). This uses P=p+δ.

The bounds δ≤T, X≤BT and 4q<BP give 8L≤11PY. Also δT(1+B)≤2Y, pX≤PY/4 and 2CPT²≤2PY, so R<4PY. For C=1 improve to R<2PY using 2≤B and P≥5.

* For C=1 both sides are even, so Y≤p gives equality modulo 2pP with both sides smaller than that modulus. But L≡0 and R≡2 modulo 4.
* For C=B both sides are divisible by 4, so Y≤p gives equality modulo 4pP with both sides smaller than that modulus. But R≥2PY, contrary to 8L≤11PY.

This leaves equal prime factors, wider separations and the unrestricted logarithmic bound open.
