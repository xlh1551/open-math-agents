# Composite binary exponents after Jade

**Proof plan.** This note describes the proposed proof and its arithmetic checks. Consult the current Lean files and their audits for the verified scope. The original cost bound, Birch alternative and Erdős 1052 remain open.

## Target

Assume FiveNoFive.Data n S, CamelliaFree n S d and e = v₂(n) = p r with p prime and r > 1. Put j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋, u = |e−2j|. The proposed pointwise range on **both** sides of the midpoint is

    2^(u+r) ≤ 4p    implies    4h+s ≤ e+15.

Thus failure would give u+r ≥ ⌊log₂ p⌋+3 for every proper prime divisor p of e. This improves the estimate for candidates with one large prime factor and small cofactor. For prime e itself use [Jade](../jade/README.md), with a wider range. There is no claim of a general logarithmic range independent of r.

## Common reduction

Suppose the target fails and 2^(u+r) ≤ 4p. Write

    g = e+4−4h,    K = (u+g−4)/2,
    P = ⌊e/2⌋,    R = ⌊r/2⌋,    L = (u+r+2)/2,
    B = 2^u,       A = 2^j,      X = 2^(j−h),      D = A−d.

By [iris_candidate](../iris/IrisCandidate.lean), e ≥ 65536, 146u < e and 3 ≤ g ≤ s−12, using [gardenia_data](../gardenia/GardeniaData.lean) for the lower bound. Since e ≡ 1 modulo 6 and 5 ∤ e, p,r are odd and r ≥ 7. Also u is odd. The height h is odd, so g ≡ e modulo 8. Use [camellia_residue](../camellia/CamelliaResidue.lean) for 120e ∣ d−1 and WattlePath d, hence Ivy(d−1) by wattle_ivy. The single path or fern_strict gives X ≤ D < 2X. These estimates apply on both sides. In the proposed range u+r ≤ s+2 since p ≤ e. Thus j ≥ 4(u+r)+4 and 2^h > 3e follow from the large lower bound on e. For instance 32(s+3) ≤ 2^s for s ≥ 16 by induction, and 2^s ≤ e < 2^(s+1).

Choose q from PeonyLower when 2j < e or NettleUpper when 2j > e. They give respectively

    lower      dq = B D²+1,     qd ≡ B d²+1   modulo 2^j,
    upper      dq = D²+B,       qd ≡ d²+B     modulo 2^j.

In both cases the existing limit gives q < 2^(K+6), so

    q² < 2^(u+g+8) ≤ B p r/16 ≤ p² r/(4·2^r) < p².

Consequently q < p, and qD+B < A since B ≤ p, X ≥ 1 and 2^h > 3e. With c = D/X we have

    1 ≤ c < 2,     q−1 < 2^K c² < q,     2^K < q ≤ 2^(K+2).

For Lean, avoid fractions by multiplying by X². In the lower case B X² = A·2^K and in the upper case X² = A·2^K. Expand qA = qD+dq.

## Two congruences determining a sign

Let χ be +1 if p ≡ 1 or 7 modulo 8 and −1 if p ≡ 3 or 5. Euler's criterion as in [jade_sign](../jade/JadeSign.lean) gives 2^(p/2) ≡ χ modulo p, using integer division in this formula. Since P = ⌊p/2⌋ r + R and r is odd,

    2^P ≡ χ 2^R,    2^e ≡ 2^r    modulo p.

Use ZMod p for the sign calculation or apply Odd.neg_pow. The lower expansion is jade_identity. The upper expansion is the same elementary square calculation with j+1=P+(u+3)/2 and 2j=e+u.

    lower    d(2^P 2^((u+3)/2)+q) = 1+2^e+B d²,
    upper    d(2^P 2^((u+3)/2)+q) = d²+B+B 2^e.

Put C=1 in the lower case and C=B in the upper. Reducing modulo p and using d ≡ 1 yields

    q+χ 2^L ≡ 1+B+C 2^r   modulo p.

The same congruence holds modulo 8 because d ≡ 1 and the large powers vanish. The two natural sides (move 2^L to the right for χ negative) are strictly below 8p. Indeed 2^L ≤ 2^(u+r)/8, B ≤ 2^(u+r)/128 and 2^r ≤ 2^(u+r)/2. Coprimality of 8 and p thus gives exact equality

    q = 1+B+C 2^r−χ 2^L.                            (1)

Modulo 3 the expansion gives this same relation with sign (−1)^⌊p/2⌋ because 2 ≡ −1 and r odd. Opposite signs would give 3 ∣ 2·2^L. This already excludes p ≡ 5 and 7 modulo 8. In the remaining cases (1) holds with

    χ = +1,    p ≡ 1,    g ≡ r    modulo 8,
    χ = −1,    p ≡ 3,    g ≡ 3r   modulo 8.

## Reusable binary observations

Ivy(d−1) means every maximal run of ones in v=d−1 has length divisible by 4. Formally prove the following two lemmas by induction on Ivy using its zero, even and ones constructors.

* If Ivy z and z/2^a = 2V then Ivy V. In the even case divide out 2 unless a=0. In the ones case a<4 is impossible, otherwise divide by 16.
* If Ivy V and V+1 ≡ 2^l modulo 2^(l+1), then l is a multiple of 4. In the even or zero case l must vanish. In the ones case l≥4 and one divides by 16.

These lemmas read an initial run of ones after any zero. A convenient general version for an interior run beginning at bit i+1 with length l assumes

    v/2^i ≡ 2(2^l−1)    modulo 2^(l+2).

This avoids defining any binary string function. For the special length 1 use iris_forbidden directly. In computations below v₂ records exact powers of two, calculable by congruences without importing valuation machinery.

At the high end if X ≤ 2^b (D−X) < 2X for b ≥ 1 then **b ≡ 1 modulo 4**. The highest two bits of D are at a=j−h and a−b. The bits of v=2^j−1−D between them form a run of b−1 ones bounded by zeros. Alternatively apply [iris_parent](../iris/IrisParent.lean) once to the leaf, as in iris_prefix. The identity X=2^cost·2^f and 2^f ≤ D−X < 2·2^f determines b uniquely. In particular c ≤ 17/16 or c ≥ 3/2. The interval for c between these values is forbidden.

## Upper side

Put T=u+r and a=q−1−B=2^T−χ 2^L. Since T≥8 and L=T/2+1,

    (7/8)·2^T ≤ q < (5/4)·2^T,    K−T ∈ {−2,−1,0}.

The quadratic congruence becomes

    v(1−B+v−a) ≡ a   modulo 2^j.                  (2)

The coefficient of v is odd, hence v=2^L V with V odd. Divide (2) by 2^L and reduce modulo 2^L, obtaining

    V(1−2^u) ≡ −χ+2^(L−2)   modulo 2^L.           (3)

### Negative sign

If u≥3, (3) gives V ≡ 1 modulo 4, an isolated one. If u=1 it gives V ≡ −1−2^(L−2) modulo 2^L. The initial run has length L−2=(r−1)/2, so r ≡ 1 modulo 8. Now g ≡ 3r implies K−T ≡ −2 modulo 4. Hence K=T−2, contradicting q>2^T.

### Positive sign

If u ≠ L−2, then (3) gives v₂(V+1)=min(u,L−2). Since u is odd this requires L−2 ≡ 0 modulo 4, or T ≡ 2 modulo 8. But 2(K−T) ≡ −T−4 modulo 8 because g ≡ r. None of −2,−1,0 is then possible for K−T.

If u=L−2 then r=u+2, a=4B(B−1) and q<2^T. Hence K<T and K−T ≡ −u−3 modulo 4. It follows that u ≡ 3 modulo 4. Rewrite (2) as

    (v+4B)(1−B+v) ≡ 4B² v   modulo 2^j.

The coefficient 1−B+v is odd and v₂(v)=u+2. Thus v+4B=2^(3u+4) W, W odd. Divide by 2^(3u+4) and reduce modulo 2^(u+1). Since v/(4B) ≡ −1 modulo 2^(2u+2), this gives W(1−B) ≡ −1, so W ≡ −1−2^u modulo 2^(u+1). The bits of v starting at offset 3u+4 are those of W−1. The first bit is zero and the next u−1 bits are ones followed by zero. But u−1 ≡ 2 modulo 4.

## Lower side

Now a=q−1−B=2^r−χ 2^L and the quadratic congruence becomes

    v(1−B+a−Bv) ≡ −a   modulo 2^j.               (4)

All calculations modulo powers of two may be done in integers. In particular (4) has odd coefficient on v.

### Case u ≥ r

Put δ=(u−r)/2 and l=δ+1, so L=r+l. Here a=2^r(1−χ 2^l). Divide (4) by 2^r using v=2^r V, V odd, and add the coefficient to both sides.

    (V+1)(1−B+a−Bv) ≡ χ 2^l+2^r(1−χ 2^l)−B(1+v)    modulo 2^(j−r).

For δ=0 the right side has valuation 1, impossible. For δ>0 and l≠r its valuation is min(l,r). Since r is odd, this forces l<r and l ≡ 0 modulo 4. In the tie l=r we have u=3r−2. For χ negative the valuation is 2r, impossible. For χ positive the valuation is r+1, hence r ≡ 3 modulo 4. But 3B/4 < q < B so K−u is −1 or −2, whereas K−u ≡ −δ−2 = −r−1 ≡ 0 modulo 4.

It remains to exclude l<r and δ ≡ 3 modulo 4. Here

    q = 1+B(1−χ 2^(−δ))².

For χ positive, 3B/4 < q < B. Since K−u ≡ −δ−2 ≡ −1 modulo 4, K=u−1. The bounds q−1 < 2^K c² < q give 3/2 < c² < 2, in the forbidden interval. For χ negative, B < q < 4B/3 and K−u ∈ {−1,0}. But K−u ≡ r−δ−2 modulo 4 is even, hence K=u. This gives

    1+2^(−δ) < c < 1+2^(1−δ).

The upper bound follows from 1/B < (1+2^(1−δ))²−(1+2^(−δ))². This forces the first parent cost δ ≡ 3 modulo 4.

### Case r > u

Put δ=(r−u)/2 and l=δ−1≥0, so L=u+l+2. Here a=2^L(2^l−χ). Write v=2^L V and reduce (4) after division by 2^L.

    V(1−2^u) ≡ χ−2^l   modulo 2^L.                (5)

For χ positive and l=0, (4) forces v divisible by 2^j, impossible for 1<d<2^j. If χ negative and l=0 or χ positive and l=1, the odd part of V is −1−2^u modulo 2^(u+1), giving a run of odd length u.

For χ positive and l≥2, u≥3 gives V ≡ 1 modulo 4, impossible. When u=1, (5) gives V ≡ −1+2^l, so l ≡ 0 modulo 4. Now 3·2^r/4 < q < 2^r and K−r ≡ −δ−2 ≡ 1 modulo 4, impossible.

For χ negative and l≥1, (5) gives three short expansions.

* If l>u, V ≡ −1−2^u modulo 2^(u+1), a run of odd length u.
* If l=u, V ≡ −1−2^(u+1)−2^(2u+1) modulo 2^(2u+2). The first run has length u+1. If this is divisible by 4 then the second run of length u−1 is forbidden.
* If l<u, V ≡ −1−2^l−2^u−2^(u+l) modulo 2^(u+l+1). The bottom u+l+1 bits are ones except at l,u,u+l. The first run has length l, so 4 ∣ l. The run between u and u+l has length l−1, impossible.

The expansions follow by multiplying by 1−2^u and dropping terms of sufficiently high order. This finishes the proposed case analysis.

## Range refinements

For a lower gap the common reduction can use two weaker assumptions simultaneously, 2^max(u,r) ≤ 2p and r·2^u ≤ 16p. Then q<p by the same limit and 1+B+2^r+2^L ≤ 1+4·2^max(u,r). To avoid close endpoints compare the difference with 8p, using q>1, or use the simpler 2^max(u,r) ≤ p. For p ≡ 1,3,5 modulo 8 the moduli for equality lifting can be enlarged to 120p, 24p and 40p respectively using d ≡ 1 modulo 15 and the matching sign modulo 3 or 5. None of these possible refinements are needed for the first target.

A wider common range is 2^(u+r) ≤ 7p. In fact with Y=2^(u+r),

    1+B+C 2^r+2^L ≤ (1/256+1/128+1+1/8) Y = 291 Y/256.

Since 291·7 < 256·8, this suffices to lift modulo 8p, using 16q² < Bpr ≤ Yp to get q<p. With the moduli Mp for M=120,24,40,8 in the four residue classes, one can use Y ≤ (7/8)Mp in the same argument. Here q < Mp/4 still follows from 16q² < Yp.

## Shorter negative-sign argument using 5

This alternative can replace all the negative-sign run cases above. For p ≡ 3 modulo 8 put E=2^((p−1)r/2) modulo 5, so E=2 for r ≡ 1 modulo 4 and E=3 for r ≡ 3 modulo 4. Compare (1) to the expansion modulo 5 with d ≡ 1. Since 2^P ≡ E·2^R and 2^e ≡ E²·2^r, subtraction gives

    (E−χ)(2^L−C·2^r(E+χ)) ≡ 0    modulo 5.

For χ=−1 neither possible E equals χ. Hence 2^L ≡ C·2^r or 2C·2^r, respectively. The order of 2 modulo 5 is four.

* On the upper side u+r ≡ 2 or 0 modulo 8, respectively. Thus K−(u+r) ≡ 2 or 1 modulo 4 since g ≡ 3r. Neither is possible since 2^(u+r) < q < 2^(u+r+1).
* On the lower side u−r ≡ 6 or 0 modulo 8, respectively. If r>u put δ=(r−u)/2. Then δ ≡ 1 or 0 modulo 4 and K−r ≡ 2 or 1 modulo 4. For δ≥2 one has 2^r < q < 2^(r+1), impossible. For δ=1 only K−r ≡ 2 is permitted, but 2^r < q < 4·2^r. When u=r use the isolated initial one from (4).
* For u>r put δ=(u−r)/2. Then δ ≡ 3 or 0 modulo 4 and K−u ≡ 0 or 1 modulo 4. Here δ≥3 so B < q < 2B, forcing K=u and δ ≡ 3 modulo 4. The first parent rule above completes the contradiction.

For p ≡ 1 modulo 8, the powers automatically agree modulo 15. One cannot rely on a further mismatch at a prime dividing r, since p ≡ 1 modulo 2φ(r) would give 2^P ≡ 2^R and 2^e ≡ 2^r modulo r as well.

## Recommended shorter plan for the remaining classes

This update unifies both sides and avoids all ties and multi-run checks. The [Kalmia range](KalmiaRange.lean) now covers p ≡ 5 or 7 with the larger window 2^(u+r) ≤ 7p. The arguments below are proof designs for the other two residue classes.

Define T, m, b as follows, with C the same quantity as in the common reduction.

| Side | T | m | b | C |
|---|---|---|---|---|
| 2j < e | max(u,r) | min(u,r) | T | 1 |
| 2j > e | u+r | 0 | r | B |

Set δ=(T−m)/2, so T=m+2δ, T+m=u+r, C=2^(T−b) and L=m+δ+1. In both cases b is odd and at least 7. The exact equation is

    q = C + 2^m (2^δ−χ)².

Use 2K=u+g−4 and g ≡ e modulo 8. For χ positive, K−T ≡ −δ−2 modulo 4. For χ negative, K−T ≡ r−δ−2 modulo 4. In Lean these are congruences of integers or rearranged natural equalities with only positive terms. Use the size bounds for c above and retain the first parent restriction.

### Negative sign via the congruence modulo 5

The preceding calculation modulo 5 leaves just three cases. The congruence is 2^L ≡ C 2^r if r ≡ 1 modulo 4, and 2^L ≡ C 2^(r+1) if r ≡ 3 modulo 4. The difference L−r−(T−b) is 1+δ on the lower side when u>r, and 1−δ otherwise. Thus

| r modulo 4 | δ modulo 4 | K−T modulo 4 | Further condition |
|---|---|---|---|
| 1 | 3 | 0 | Lower with u>r |
| 1 | 1 | 2 | |
| 3 | 0 | 1 | |

Since 2^T < q < 8·2^T, K−T is in {−1,0,1,2}. The second row would give K=T+2, impossible for δ≥1 since q<4·2^T. The third row gives K=T+1, forcing δ=0 since δ≥4 gives q<2·2^T. At δ=0 the formula yields 2<c²<9/4, in the forbidden first-parent interval. The first row gives K=T=u and C=1. As before 1+2^(−δ)<c<1+2^(1−δ), so the first parent would have cost δ ≡ 3 modulo 4.

### Positive sign

When δ=0, q=1 on the lower side, already impossible. Otherwise 2^T/4 < q < 2·2^T, so K−T lies in {−3,−2,−1,0}.

* For K=T−3, q≤2^T/2 forces δ=1. The expression for q yields 2<c²<9/4, impossible.
* For K=T−1, δ ≡ 3 modulo 4, so 3/2<c²<9/4, also impossible.
* For K=T, δ ≡ 2 modulo 4. The inequality q>2^T forces C>2^m (2^(δ+1)−1), hence the upper side with u≥L. Formula (3) reduces to V ≡ −1+2^(L−2) modulo 2^L. Thus its initial run of ones has length L−2=δ−1 ≡ 1 modulo 4, impossible.
* For K=T−2, δ is a positive multiple of 4. The inequality q≤2^T gives C≤2^m(2^(δ+1)−1), hence b≥δ. In fact b>δ by parity. The following single argument handles both sides.

### Reading the high bits when K=T−2

Let a=j−h, X=2^a, Y=2^(a+1−δ), Z=2^(a−b) and D₀=2X−Y=Y(2^δ−1). Use M=B on the lower side and M=1 on the upper side. From u+r≤s+3, q<p and a>3s+15 one obtains (2q+1)2^δ<Z, C≤X. The powers in the exact equation now satisfy

    (q−C) X² = 2^K D₀²,    4·2^K·Z = C X,    M X² = A·2^K.
    A q = M D² + C + qD = M(D₀²+4XZ).

Since 2^δY=2X and Z<Y,

    C+qD ≤ (2q+1)X < YZ ≤ M Z(2Y−Z).

Expand the squares to obtain (D₀+Z)²<D²<(D₀+2Z)². Thus

    (d−1)/Z = (A−2X)/Z + 2^(b+1−δ)−2

using integer division. Since 2X divides A and 2X/Z=2^(b+1), this quotient is congruent to 2(2^(b−δ)−1) modulo 2^(b−δ+2). The run between zeros has length b−δ, which is odd. This contradicts Ivy(d−1).

The same run-reading lemma with δ=1 and D₀=X gives the first parent restriction directly from Ivy. In that application the assumption is simply D₀+Z ≤ D < D₀+2Z. It forces b−1 divisible by 4.
