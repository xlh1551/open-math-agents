# Erdős 1052 | Height estimates on 22–23 December 2026

## What is proved

For a putative unitary perfect number n in the restricted five-prime case, suppose d > 1 divides 2ᵉ+1, is coprime to 3 and has an associated forest with zero odd cost. The [exact assumptions](../camellia/README.md) are `FiveNoFive.Data n S` and `CamelliaFree n S d`. Set

- e = v₂(n), the exponent of 2 in n,
- s = ⌊log₂ e⌋ and j = ⌊log₂ d⌋+1,
- h = the least odd integer at least j−⌊log₂(2ʲ−d)⌋.

The central goal **4h+s ≤ e+15** remains open in general. The new results apply to every width j except where a width restriction is explicit. They do not prove the original cost bound or solve Erdős 1052.

| Cases | Lean-checked conclusion | Proof guide |
|---|---|---|
| Low \(j-h\) bits of \(2^j-d,d-1,d\), \(s\ge128\), \(t=\lfloor\log_2 s\rfloor\) | At any shift from 1 to \(\sqrt e\), the mismatch count \(r\) satisfies **\(20tr\ge s^2\)**. If each segment has its own period in that range, its partition needs at least \(s^2/(32t)\) internal cuts. | [Echinacea](../echinacea/README.md), [Gentian](../gentian/README.md) |
| Width gap \(u=\lvert e-2j\rvert\) near its limit, \(g=e+4-4h\), \(\Delta=(3e+2u)g-2u^2\) | For \(u>2g\), the fractional part of \(j/u\) lies within \(\Delta/(3u^2)\) of 1/6, 1/3, 2/3 or 5/6. | [Hellebore](../hellebore/README.md) |
| Exponents \(e\le N\) with \(\Delta\le Bu\) | If \(B^6\le N\) and \(N\ge2\), the number \(P\) of such exponents admitting a failure satisfies **\(P^6\le2^{27}\lfloor\log_2 N\rfloor^9N^5\)**. | [Iberis](../iberis/README.md) |
| Every width, with \(l=\nu_2(d-1)\) | **\(2u^2+4ul<(3e+u)g\)**. For \(u>2g\) add \(12ur\) on the left for any saving \(r\) in [Muscari](../muscari/README.md). | [Azalea](../azalea/README.md), [Zauschneria](../zauschneria/README.md) |
| Exponents with \(s\ge128,\ \Delta\le Bu,\ B^6\le e\) | **At most one height per exponent.** For \(a=\lfloor(2s-21-3(t+1))/6\rfloor,\ t=\lfloor\log_2 s\rfloor\), let \(Z\) be the largest power of two at most \(a+2\). Then \(g=e\bmod(1260Z)\) and \(a+4\le g\le s-12\). Each \(2^i(2^h-2)+1\) for \(0\le i\le a\) must be prime. | [Quassia](../quassia/README.md) |
| All widths, \(E=(3e+u)g-2u^2+12u\) | If \(32E\le5e\), then \(h\equiv1\bmod12\) and \(g\equiv1\bmod6\). | [Plumeria](../plumeria/README.md), [Orlaya](../orlaya/README.md) |
| Lower side with \(u>2g,\ D=2^j-d,\ X=2^{j-h}\) | \(5e<(2^g-1)E\). If \(2D<3X\), then \(2u^2+9e<(3e+u)g+51u\). | [Nigella](../nigella/README.md), [Muscari](../muscari/README.md) |
| Quotient q with 2m = e + abs(e−2j) + 4 − 4h and W = 2ᵐ⁻² | Every failure satisfies both **(q−W)² > W** and **(4W−q)² > 4W**, at every width. | [Pansy](../pansy/README.md), [combined theorem](../pansy/PansyBounds.lean) |
| First interior center, w = m−2 ≥ 3 | **(4q−9W)² > 36W** on both sides of e = 2j. | [Rhubarb](../rhubarb/README.md), [combined theorem](../rhubarb/RhubarbBounds.lean) |
| Second interior center, w ≥ 5 | At U = 49W/16, **16(q−U)² > q+U** on both sides. | [Scilla](../scilla/README.md), [combined theorem](../scilla/ScillaBounds.lean) |
| Family of centers, 2a < w | At U = (2−2⁻ᵃ)²W, \(2^{2(a+1)}(q-U)^2>2(q+U)\) if a is odd or q ≢ 3W modulo 15. | [Tilia](../tilia/README.md), [theorem](../tilia/TiliaFamily.lean) |
| Initial run in d−1, with a extra zeros followed by b ones | **2b ≤ m** unless a is even, a ≥ 4, 2a < w, and q ≡ 3W modulo 15. | [Verbascum](../verbascum/README.md), [combined theorem](../verbascum/VerbascumBounds.lean) |
| Every exponent with 2j ≤ e, including every prime failure | Both **(q−W)² > W** and **(4W−q)² > 4W** hold without any additional width condition. | [Kunzea](../kunzea/README.md), [combined theorem](../kunzea/KunzeaSquare.lean), [prime corollary](../euphorbia/EuphorbiaSquare.lean) |
| All exponents, all widths | Failures have at most four prime factors counted with multiplicity. The limit drops to two for e ≤ 2j+25s. The small cases use the original classification. | [Parsley](../parsley/README.md) |
| Any failure, with g = e+4−4h and N path nodes | For t = j−h+2−N, **e < gt²** and t ≡ 1 modulo 4. | [Wintergreen](../wintergreen/README.md) |
| Low j−h bits of d, d−1 or 2ʲ−d | For every period p from 1 through s, the bits must differ at least ten times from their shifts by p. Even a partition into ten pieces with independently chosen periods in this range is impossible at a failure. | [Xeranthemum](../xeranthemum/README.md) |
| Any e with 0 < u = e−2j ≤ s, for any signed R ≡ 2^⌊e/2⌋ modulo e | A failure requires **2ᵘ < 648R²** and **2^(u+g) < 2²³R⁴**, where g = e+4−4h. | [Bellflower](../bellflower/README.md) |
| Prime e in any N-term progression of positive step, with 3(e−2j−s) ≤ 5⌊log₂ N⌋+6 | The number P of positions admitting a failure satisfies **P⁸⁶⁴ ≤ C N⁸⁴⁷** with an absolute constant C. | [Amaranth](../amaranth/README.md) |
| Prime e in any interval of length N with e ≤ 2j+s+2⌊log₂ N⌋ | The number P of positions admitting a failure satisfies **P¹⁶² ≤ 2⁹⁷⁰⁰N¹⁵⁵**. The starting point is arbitrary. | [Yellowwood](../yellowwood/README.md) |
| Any interval of length N | For t = ⌊log₂ N⌋ the number P of distinct exponents admitting a failure satisfies tP ≤ 14N. | [Zamia](../zamia/README.md) |
| e < 524,599 | The central goal holds. For e < 2²¹ any failure has e modulo 240 in {7, 151, 163, 199, 211}. | [Jasmine](../jasmine/README.md) |
| e < 2³⁹ and e ≤ 2j+28 | The central goal holds, including every e < 2j in this range. | [Dill](../dill/README.md) |
| For u = e−2j ≥ 0 and g = e+4−4h, suppose d ≡ ±A modulo 2ʷ, 0 < A ≤ 2ᵖ, u < 2w ≤ 2u and 4p+g ≤ u | Any failure requires **A > 4,157,528,342,528**, u ≥ 181, 17w+3 ≤ 10u, g ≥ 7 and j ≡ 1 modulo 4. | [Wallflower](../wallflower/README.md), [Tulip](../tulip/README.md), [Ursinia](../ursinia/README.md) |
| e < 2j, δ = 2e−4h−2j | **δ ≥ 44**. For k = 4⌊(δ+16)/8⌋+1, t = δ/2+3 and a = ⌊t/2⌋, **1+2⁻ᵏ ≤ (2ʲ−d)/2ʲ⁻ʰ < 2−2⁻ᵃ**. | [Olearia](../olearia/OleariaGap.lean), [Malva](../malva/MalvaBound.lean), [Ruellia](../ruellia/README.md) |
| u = e−2j > 2g, N = ⌊j/u⌋+1 | If dB ≡ z modulo 2ᵗ with 0 < B < z ≤ 2ᵖ, then **2u²+u min(4t,u)+12ur < (3e+u)g+4u(2N+1)p** for every permitted saving r. This also holds for any d modulo 2ᵗ at most 2ᵖ. | [Indigofera](../indigofera/README.md), [Muscari](../muscari/README.md) |
| e < 2j, e a prime square, e < 2⁸⁵ | The central goal holds. | [Fennel](../fennel/README.md) |
| Prime e with Ae ≡ c modulo 2ˢ, A positive odd, A ≤ 2ᴸ, −2ᴸ ≤ c ≤ 2ᴸ | A failure needs **18⌊log₂ s⌋ ≤ 589+5(e−2j−s+L)**. The earlier polynomial estimate remains useful for smaller s. | [Snowdrop](../snowdrop/README.md), [Ranunculus](../ranunculus/README.md) |
| Prime e with odd A,C ≤ 2ᴸ and distance between Ae and C·2ᵃ at most 2ᴸ | Any failure requires **2a+3⌊log₂ a⌋ ≤ e−2j+g+4L+3⌊log₂(2g+3L+3)⌋+163**. For A ≤ C the logarithm on the right may use 2g+3. | [Veronica](../veronica/README.md), [Uvularia](../uvularia/README.md) |
| Prime e = 2ᵃ+c, a ≥ 2, −2ᴸ ≤ c ≤ 2ᴸ, L < a | For g = e+4−4h a failure needs **2a+⌊log₂ a⌋ ≤ e−2j+g+2L+⌊log₂(2g+3)⌋+67**. | [Sundew](../sundew/README.md) |
| Prime e within 15 of 2ᵃ, a ≥ 57 | A failure needs e−2j ≥ s+46. The Mersenne case needs e−2j ≥ s+57. | [Hyssop](../hyssop/README.md), [Indigo](../indigo/README.md) |
| e = 80Pᵧ+1 for y ≥ 9, with Pᵧ the product of primes through y | 4h+2s ≤ e+7. A separate 512-bit prime E satisfies 4h+2s+7 ≤ E at e = E. | [Lotus](../lotus/README.md) |
| Arbitrarily long runs of consecutive e above any prescribed bound | 4h+3s+4 ≤ e throughout each constructed run. | [Meadowsweet](../meadowsweet/README.md) |
| Each odd residue modulo 16 | Infinitely many e = X²+X+1 in that residue satisfy 4h+s ≤ e+1. Every prime factor can be required to exceed a given threshold and be 1 modulo 6. | [Narcissus](../narcissus/README.md) |

The infinite families are families of exponents. Existence of a witness n at one of these exponents is a separate question. The first exponent left by the all-width finite analysis is e = 524,599 with h = 131,149. This is a necessary candidate only.

## How many prime factors can a failure have?

[Oregano](../oregano/README.md) and [Parsley](../parsley/README.md) prove that for **every divisor p > 1 of e** and a = max(225,p), the inequality e < 9a⁴(e+4−4h) holds. At a failure this implies e < 9a⁴(s−12).

- Every failure has **at most four prime factors**, including multiplicity.
- When e ≤ 2j+25s, any failure has **at most two**. In the composite case e = pr, with p ≤ r both prime, p ≥ 1777 and r ≥ 1987.

The portable proof gives the two counts starting at 2⁴⁰ and 2³³ respectively. [IndexBounds](../parsley/IndexBounds.lean) uses the original small-index classification to cover the smaller exponents. The archive contains this separate source and its audit. Replaying the classification step requires the original project dependencies.

## Prime exponents near multiples of powers of two

**[Xanthium](../xanthium/README.md) allows exponentially growing multipliers.** For every fixed B and b, there exist constants D and C such that a failure at prime e with e ≤ 2j+s+b and |e−A·2ᵃ| ≤ B requires

    a ≤ D⌊log₂ A⌋ + C    for every positive multiplier A satisfying the distance bound.

In particular, there is an H ≥ 1 such that once a is sufficiently large, the height estimate holds for e ≤ 2j+s+b at all these prime exponents with 1 ≤ A ≤ 2^⌊a/H⌋. This includes 1 ≤ A ≤ aᵗ for any fixed t once a is large enough. The argument gives existence of constants. The thresholds can be extremely large.

[Valerian](../valerian/README.md) proves that **for any fixed B and b**, once a is sufficiently large, every failure with prime e, 1 ≤ A ≤ B and |e−A·2ᵃ| ≤ B satisfies 2j+s+b ≤ e. This is the earlier bounded-multiplier version.

### Explicit estimates near powers of two

For prime e write u = e−2j. If a ≥ 56 and |e−2ᵃ| ≤ 15, then [Rue](../rue/README.md) proves that a failure needs

    5s + 18⌊log₂ s⌋ ≤ 5u + 475.

Thus u−s must eventually exceed every fixed bound. For example, s ≥ 2⁴⁵ gives u ≥ s+67. The constant bounds above apply at much smaller exponents.

[Quinoa](../quinoa/README.md) proves the same growth for every fixed upper offset bound. When e ≤ 2ˢ+2ᴸ the right side becomes 5(u+L)+437. This estimate also holds when e modulo 2^⌈s/2⌉ is at most 2ᴸ.

## A restriction on every shifted value

Write Y = ⌊(d−1)/2ⁱ⌋ for any i ≥ 0. [Saffron](../saffron/README.md) proves that **Y+1 has no odd prime factor below 2ʰ−1** for any failure. This gives an explicit limit on how many low bits of Y can satisfy certain congruences. It holds even for composite e.

[Tarragon](../tarragon/README.md) makes the restriction apply to all sufficiently high powers Qⁿ of an odd denominator Q. For p dividing Q, it suffices to take n ≥ vₚ(2^φ(Q)−1).

[Ulmus](../ulmus/README.md) applies this to a quadratic congruence. For a fixed odd Q > 1, fixed integers A, B and C a fixed power of two, put X = 2ʷ. If e ≥ 8Q and (Q+AX+BX²)d ≡ 1+CX²d² modulo 2ʲ, then there is a fixed K such that w < K or j < Kw.

[Wisteria](../wisteria/README.md) allows the coefficients to grow. For fixed Q and a prime p dividing Q set D = 2(vₚ(2^φ(Q)−1)−1). When |A| ≤ 2ʳ, |BQ| and C are at most 2²ʳ, the conclusion becomes w ≤ Dr+K or j < (D+1)w.

## How often could the height estimate fail?

[Zamia](../zamia/README.md) covers **all widths and all exponents** under the hypotheses above. In any interval of length N, let P count distinct exponents with a failure and t = ⌊log₂ N⌋. Then

    t P ≤ 14 N,     improving to t P ≤ 10 N for t ≥ 83.

This gives zero upper Banach density. The proportion of possible exceptions tends to zero uniformly over all starting points. For any fixed positive step D the same conclusion holds along arithmetic progressions, with a bound depending on D.

[Ylang](../ylang/README.md) counts positions in **any arithmetic progression** E, E+D, …, E+(N−1)D with E ≥ 0 and D ≥ 1. Count a position once if e there is prime and some d gives a failure with e ≤ 2j+s+b. For that count P,

| Allowance | Uniform bound |
|---|---|
| Any fixed b ≥ 0 | P¹⁸ ≤ 2^(18(52+b)+5) N⁵ |
| 3b ≤ 2⌊log₂ N⌋ | P¹⁸ ≤ 2^953 N¹⁷ |
| b ≤ 2⌊log₂ N⌋ and 2ᵇ divides D | P⁶ ≤ 2^317 N⁵ |

In each case the fraction of positions tends to zero as N grows, even as the starting point and spacing vary. The constants are large. These estimates allow individual failures, and the fraction is measured among all N positions.

## Counting chosen height gaps

Write g = e+4−4h. In any interval of length N with t = ⌊log₂ N⌋, [Aster](../aster/README.md) bounds the count P of distinct exceptional exponents with g ≤ Z by **t²P ≤ 6145 NZ**. When 2Z ≤ t the same estimate holds for every exponent admitting a restricted witness with g ≤ Z, even without assuming failure. A separate bound works for any finite set of allowed gaps when t ≥ 252.

[Berberis](../berberis/README.md) allows any set G(s) of o(s) gaps chosen separately at each s = ⌊log₂ e⌋. Only o(π(N)) exponents up to N can admit a failure at one of those gaps. Here π(N) counts all primes through N, while the exceptional exponents counted can be prime or composite.

In particular for **any w(s) = o(s)**, only o(π(N)) exponents up to N can admit a small violation

    0 < 4h+s−e−15 ≤ w(s).

Larger violations remain possible. For one fixed set G at cutoff N, t ≥ 252, the count P of exceptional exponents through N with gap in G satisfies t P² ≤ 2³⁰ |G| π(N)².

## Repeated bits at any position

[Crocus](../crocus/README.md) gives a test for **a single possible failure**, whether e is prime or composite. In the low ℓ = j−h bits of any of d, d−1 and 2ʲ−d, take v consecutive digits starting anywhere. If those digits repeat with period p ≥ 1, even with a partial last repeat, failure requires

    125v < 7e + 300p,    5v ≤ ℓ + 6(|e−2j|+s+2p+6) + 2.

Thus one block of length at least e/16 with period at most e/370 proves the height estimate. The same holds for length at least e/17 with period at most e/850. Period one includes a run of either all zeros or all ones.

[The signed congruence theorem](../crocus/CrocusFailure.lean) gives the same bounds if W(2ʲ−d) ≡ T modulo 2^(a+v) for a+v ≤ ℓ, odd 1 ≤ W ≤ 2ᵖ and |T| ≤ 2^(a+p). This leaves open the case of irregular digits.

## Path length and scattered digits

Let N count the labels in the forest of d. On failure they form a single path. [Daffodil](../daffodil/README.md) gives **both bounds at every width, including composite exponents**.

    12e < 25N²,    e < 12g(ℓ+2−N)²,    where g = e+4−4h and ℓ = j−h.

If z is any label except 2ʰ−1, then its individual cost v = v₂(z+1) also satisfies 125v < 7e+125.

For any odd 1 ≤ W ≤ 2ᵖ put U = W(2ʲ−d), L = ℓ+p+1 and f = (|e−2j|+g)/2+2p. If n and r count the binary ones in U and 2ᴸ−U respectively, a failure needs

    2L ≤ n(n+1)+4f+2,    L ≤ 4f+3+(f+3)r+2r².

These tests include arbitrary scattered digits. For W = 1 and p = 0 the two counts are exactly N and ℓ+2−N. Intermediate counts remain possible.

## Signed half-power residues

Take any integer r congruent to 2^⌊e/2⌋ modulo e. When **e < 2j**, [Elder](../elder/README.md) proves the height estimate if |r| ≤ 180. This test uses the exponent alone once the side of 2j is known.

For a failure on this side, write u = 2j−e and t = (u+1)/2. Whenever 2ᵘ+(1−2ᵗr)² < e we also need 2ᵗ ≤ 4r² and 2ᵍ < 4608r⁸. Both conclusions apply to arbitrarily large signed remainders satisfying that condition.

[Freesia](../freesia/README.md) extends the test to **e ≤ 2j+s** for every |r| ≤ 180. It includes composite exponents with half-power congruent to either +1 or −1. In the next two positions, e ≤ 2j+s+2, a failure needs e ≡ 1 modulo 4 and r odd. In those surviving cases the quotient is exactly 1+2(2^⌊(e−2j)/2⌋−r)²−2e. For primes [Jade](../jade/README.md) already gives a stronger bound.

## Rational approximations at prime exponents

Let u = e−2j, w = ⌈s/2⌉ and A be any positive odd integer. [Gorse](../gorse/README.md) proves that at a prime failure,

    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 437

whenever Ae ≡ c modulo 2ʷ, 5A ≤ 6c and c ≤ 2ᴸ. The same bound holds for Ae = 2ᵃ+c with 0 < c < A ≤ 127 and c ≤ 2ᴸ. In particular **3e = 2ᵃ+1 permits L = 0**. This is a growing asymptotic restriction. It does not assert the existence of arbitrarily large primes of this form.

## Rational approximations with small signed remainders

[Heather](../heather/README.md) proves the same bound for **any e** with |r| ≤ 180, where r represents the half-power modulo e. For Ae ≡ c modulo 2ʷ, take A odd positive, c ≤ 2ᴸ and ⌈s/2⌉ ≤ w ≤ (u+3)/2. This version assumes 2^(u−s)c ≥ 4(3+2r²)A. For A = 1 the remaining obstruction reduces to ck = 2r², where q+ek = 1+2(2^⌊u/2⌋−r)².

[Ixora](../ixora/README.md) **removes the threshold when A = 1**. If |r| ≤ 180 and the residue of e modulo 2^⌈s/2⌉ is at most 2ᴸ, every failure has

    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 437.

For example this applies within 2ᴸ above a power of two. For fixed L and b the gap u−s must be at least b once s ≥ 2^⌊(5(b+L)+454)/18⌋. The exceptional equality ck = 2r² is excluded at large s by testing two linked strings of binary digits.

## Large multipliers and a sharper count

[Jacaranda](../jacaranda/README.md) improves the earlier constant 455 to 437 throughout the rational bounds above. It also handles the opposite sign of the residue in a second range. For prime e and odd A with Ae ≡ c modulo 2^⌈s/2⌉ and c ≤ 2ᴸ, a failure must satisfy

    16A ≤ 17c · 2^(u−s)    and    2j+s+⌊log₂ A⌋ ≤ e+L

as soon as 18⌊log₂ s⌋ > 447+5⌊log₂ A⌋. The proof uses a forbidden isolated one to rule out repeated windows when 2A < Q ≤ 3A and Qd ≡ A.

## An integral ratio at a prime exponent

[Kale](../kale/README.md) uses three separated blocks of 17 bits. For positive odd A, signed c and Ae ≡ c modulo 2ˢ, consider the integer k from the Ginger record. At a prime failure,

    (3A−ck) divides A    ⇒    4s < 3u+8⌊log₂ A⌋+21.

In the range u ≤ s+24 the coefficient k can be computed just from e and u. The underlying inverse obstruction holds for either sign and allows a growing multiplier. It leaves nonintegral ratios to be addressed separately.

## Nonintegral ratios

[Larkspur](../larkspur/README.md) treats an odd signed multiplier P and an odd Q with a prime factor p that does not divide P. If X = 2^⌊s/2⌋, Pq = Q+αX+βX² and qd ≡ 1+2ᵗX²d² modulo 2ʲ, the coefficient and width conditions in the linked theorem force **s < 2^(16R)** at a failure. Here R ≥ 16 bounds |P| and 4Q < R, with |α| ≤ R², |βQ| and P²·2ᵗ ≤ R⁴. This bound is explicit and holds without assuming e prime.

## Prime exponents with a small offset

[Marigold](../marigold/README.md) combines the two cases above. For **any positive odd A** and a prime failure,

    Ae ≡ c (mod 2ˢ),    0 < c ≤ 2ᴸ,    s ≥ 2^(256A)
    imply    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 437.

For any fixed signed integer c and any b ≥ 0, put R = 16(A+1+(|c|+1)·2^(b+1)). A prime failure with Ae ≡ c modulo 2ˢ and s ≥ 2^(16R) must have u > s+b. In particular u−s tends to infinity along any unbounded sequence of prime failures with Ae = 2ᵃ+c and fixed A and c. The proof gives no examples of failures.

## The first loss of divisibility

[Nolana](../nolana/README.md) gives a separate recurrence for the coefficients used in the nonintegral case. Let Λ = 2^ℓ−1 be a positive multiple of Q. Under the stated hypotheses there is a truncation at n ≤ 2ℓ−2 for which the reduced denominator fails to divide Λ but divides ΛQ²(n+2). This bounds the extra factor needed to extend the period. A single Q in this formula can fail.

## The exact order

[Osmanthus](../osmanthus/README.md) reduces the fraction from Nolana to ξ / D. With G = gcd(D,Λ), the extra factor T = D/G is the exact order of 2^ℓ modulo D. For every prime p dividing T the quotient (2^(ℓT)−1)/D exceeds 1 and is coprime to p. The full precision of the congruence for d survives cancellation.

## Counting windows before a return

[Primrose](../primrose/README.md) proves a precision bound for the reduced congruence Dd ≡ ξ modulo 2ᴶ. Suppose |ξ| < 2ᵃ and the m-bit windows of d−1 lie in a set of size C with 2ᵐ ≥ T. Under the linked failure and period hypotheses,

    J < a + ℓ max(49,C) + m + 3.

An entire cycle with T ≥ 8 forces the forbidden word 010. Shorter cycles force a divisibility collision. A partial cycle uses distinct windows, so the number of admissible words controls its length.

## Replacing the exponential threshold

[Quercus](../quercus/README.md) applies the count twice. Assume a prime failure and Ae ≡ c modulo 2ˢ with A positive odd and c signed. Write k for the Ginger coefficient and choose R ≥ 16 with A ≤ R, 2k ≤ R and 4|3A−ck| < R. Then

    s⁴ < 2⁴⁴ R⁷,    324⌊log₂ s⌋ ≤ 16888 + 295(⌊log₂ R⌋+1).

The first is useful at smaller sizes. The exponent 295/324 in the second is below one, with a larger constant.

## New thresholds for prime failures

[Ranunculus](../ranunculus/README.md) replaces Marigold’s size requirement. Assume A positive odd and Ae ≡ c modulo 2ˢ. For 0 < c ≤ 2ᴸ, either of these conditions is sufficient for 5s + 18⌊log₂ s⌋ ≤ 5(u+L)+437 on a prime failure,

    s⁴ ≥ 2⁴⁴(12A)⁷,
    324⌊log₂ s⌋ > 16888 + 295(⌊log₂(12A)⌋+1).

For any signed c with A and |c| at most 2ᴸ, put b = u−s. With no size threshold, a prime failure requires both

    4⌊log₂ s⌋ < 63 + 7(b+L),
    324⌊log₂ s⌋ ≤ 17773 + 295(b+L).

This also covers Ae+c = 2ᵃ for natural c. Each implication gives a height bound by contraposition. Neither one handles arbitrary prime exponents.

## A stronger divisibility theorem

[Senna](../senna/README.md) proves that when P, α and γ are coprime to the odd denominator Q, the first failing index satisfies Q^(n+1) ∣ (2^ℓ−1)². In particular T divides 2^ℓ−1. The proof uses the last two nonzero terms of a convolution modulo each prime of Q.

## A fixed number of shifts

[Silene](../silene/README.md) uses D ∣ (2^ℓ−1)² to show J < a + 226ℓ + 3 for the reduced congruence Dd ≡ ξ modulo 2ᴶ, |ξ| < 2ᵃ, under the stated period and height hypotheses. For T > 16 the first 225 shifts would contain eight equally spaced remainders, forcing the forbidden binary block 010 in d−1.

## Stronger width estimates for signed residues

[Snowdrop](../snowdrop/README.md) combines the square divisibility and the fixed sweep. For prime e let z = ⌊log₂ s⌋ and b = e−2j−s. Suppose odd A ≥ 1 and signed c satisfy Ae ≡ c modulo 2ˢ. If A and |c| are at most 2ᴸ, a failure requires

    18z ≤ 589 + 5(b+L).

For example, z = 64 forces b+L ≥ 113, up from 28. Both signs are covered with no minimum size requirement.

If 0 < c ≤ 2ᴸ, the stronger 18z ≤ 437 + 5(b+L) follows once 574 + 5(⌊log₂(12A)⌋+1) < 18z. For A = 2⁴⁰+1 it suffices to have s ≥ 2⁴⁵. These estimates still leave the case in which every usable pair A and c is large.

## A restriction on the quotient itself

[Spirea](../spirea/README.md) uses the lower equation dq ≡ 1 + 2ᵘd² modulo 2ʲ. Write u = 2w+t with t odd and g = e+4−4h. In a prime failure, if w ≥ g+t+3 then q cannot be 1 or −1 modulo 2ʷ. The proof uses a separated block of the bits of d−1 and does not require any small residue of e.

[Starwort](../starwort/README.md) goes further. In any prime failure, at every split u = 2w+t and for every signed δ with q ≡ δ modulo 2ʷ and |δ| ≤ 2ᴸ,

    324⌊log₂ ⌊w/(g+t+1)⌋⌋ ≤ 16888 + 295(L+5).

The convention at zero is log₂ 0 = 0. This forces the size of the smallest signed representative to grow if g and t stay bounded as w grows. Large, irregular residues remain possible.

## A logarithmic gain near powers of two

[Sundew](../sundew/README.md) applies the quotient bound to prime e = 2ᵃ+c with a ≥ 2, |c| ≤ 2ᴸ and e ≥ 2^(a−1). A failure must satisfy

    2a + ⌊log₂ a⌋ ≤ u + g + 2L + ⌊log₂(2g+3)⌋ + 67.

This holds on both sides of the power of two. For fixed g and L the required excess u−2a grows without bound. When e+1 = 4h the right side becomes u+2L+73.

## Short signed residues of d

[Sweetpea](../sweetpea/README.md) applies even when e is composite. If 2j ≤ e, set u = e−2j and g = e+4−4h. For u/2 < w ≤ u, if d ≡ −A modulo 2ʷ with 0 ≤ A ≤ 2ᵖ then a failure needs both

    u < 4p+g,      w < 3p+g.

Two separated blocks in d−1 would otherwise force incompatible residues modulo 3.

[Sycamore](../sycamore/README.md) proves w ≤ 3p+g+2 for **either sign** of d ≡ ±A modulo 2ʷ with 0 < A ≤ 2ᵖ under the same lower-side hypotheses. An expansion through the square of Aq−1 gives a second separated block of d−1.

[Tamarisk](../tamarisk/README.md) shows that a signed residue of size at most \(2^p\) in the lower case with \(u<2w\le2u\) and \(4p+g\le u\) forces \(j\equiv1\pmod4\). The key is another legal binary word obtained by shifting \(d-1\) right by \(u\) bits.

[Thistle](../thistle/README.md) proves \(A>1\) and \(5w+2\le3u\) under the same assumptions. Two low binary positions must agree or differ by one. A formula for the inverse of \(A\) bounds the smaller position independently.

[Tulip](../tulip/README.md) strengthens this to \(17w+3\le10u\). Shifting by three times the smaller position isolates a block whose value must be divisible by three.

[Ursinia](../ursinia/README.md) rules out \(g=3\) under the same assumptions, leaving \(g\ge7\). A gap of nine zeros forces the upper block to be divisible by 11. The leading digits of \(A-1\) then imply that \(2(2^j-d)<3\cdot2^{j-h}\).

[Verbena](../verbena/README.md) uses each suitable prime twice to constrain the binary words on both sides of the zero gap. A separate calculation relates the low bits of the two words via the shifted quotient.

[Wallflower](../wallflower/README.md) verifies the search at all even widths from 8 to 40 in the Lean kernel. With the same short-residue hypotheses, \(p\ge42\), \(A>121\cdot2^{35}\) and \(u\ge181\). The 42-bit survivors in the independent arithmetic check are partial patterns only.


## A stronger path bound at every width

[Wintergreen](../wintergreen/README.md) returns to all restricted height failures. If \(N\) counts the path nodes and \(r=j-h+2-N\), then
\[
e<gr^2,\qquad r\equiv1\pmod4,\qquad 4e+60\le8r^2+(|e-2j|+g+100)r+43|e-2j|+31g.
\]
This strengthens Daffodil's \(e<12gr^2\) on both sides of \(e=2j\). Counting blocks of four ones controls the product, and the divisibility test at 11 forbids long gaps on both sides of a single block. No short-residue assumption is needed here.


## How many bits have to break a pattern?

[Xeranthemum](../xeranthemum/README.md) gives a growing lower bound on departures from periodicity. In the low \(j-h\) bits of \(d,d-1\) or \(2^j-d\), let \(m\) count pairs of unequal bits \(p\) positions apart. If \(1\le p\le s\), a restricted height failure requires
\[
m\ge10,\qquad m+\lfloor\log_2g\rfloor+7\ge s.
\]
The same bounds hold for the number of errors relative to any periodic pattern of period \(p\), the number of boundaries between pieces with individually chosen periods at most \(p\), and the number of nonzero coefficients in a bounded signed expansion. The full theorem also covers larger periods with an explicit inequality.


## Counting prime failures on progressions

In any progression \(e=E+Di\) with \(0\le i<N\) and \(D,N\ge1\), count positions at which \(e\) is prime and a restricted height failure has \(e\le2j+s+2\lfloor\log_2N\rfloor\). [Yellowwood](../yellowwood/README.md) proves
\[
P^{162}\le2^{9700}D^{45}N^{155}.
\]
For \(D^9\le N\), the fraction \(P/N\) tends to zero uniformly in the starting point and step. One sample of the high bits of \(d-1\) controls the change in the auxiliary quotient. Another, at low positions, distinguishes the indices. The large constant means that the estimate can be weaker than the trivial bound in shorter intervals.


[Zelkova](../zelkova/README.md) gives a different bound without any restriction on the step. Put \(r=e-2j-s,\ g=e+4-4h\). In \(2^w\) positions, impose \(r\le A\) and \(3r+g\le s+2A\). With \(K=w+A+4\) and \(T\) the largest divisor count below \(2^{w+2A+2}\),
\[
 33^K P\le2^{52}(w+1)(A+1)T\,40^K.
\]
The central observation is that three positions with the same digit record give collinear points \((k,ik)\). Two distinct positions determine an integer whose divisors include all coefficients \(k\) in the record, and each such coefficient determines at most one position.

[Amaranth](../amaranth/README.md) proves a power saving **for every starting point and every positive step**. Now put \(w=\lfloor\log_2N\rfloor\). With \(2A\le5(w+1)\) and the same restrictions \(r\le A,\ 3r+g\le s+2A\), there is an absolute constant \(C\) with
\[
 P^{864}\le C N^{847}.
\]
In particular, this works for all prime failures with \(3r\le5w+6\), and also for \(r\le2w\) if \(g+w\le s+4\). The divisor estimate used to prove this gives a very large constant. The result concerns the fraction of progression positions, with all \(N\) positions in the denominator.


## Testing a single composite or prime exponent

[Bellflower](../bellflower/README.md) gives a test with no fixed cutoff on the signed residue \(R\equiv2^{\lfloor e/2\rfloor}\pmod e\). If \(0<u=e-2j\le s\) and \(g=e+4-4h\), failure requires
\[
 2^u<648R^2,\qquad 2^{u+g}<2^{23}R^4.
\]
For example, the composite exponent 565,597,843 has signed residue −343, excluding a failure at width 282,798,907. Lean now checks the residue and the implication for this example as well. At any lower width \(u>0\), even \(j\) rules out the exact square form \(q=1+2T^2\) for the quotient \(q=(2^u(2^j-d)^2+1)/d\).

[Calendula](../calendula/README.md) retains the sign of \(R\). For \(e\le2j+s\) and \(-993\le R\le2195\), the height inequality holds if \(e<2^{39}\), \(g<27\) or \(e\ge2j+29\). For \(29+2k\le e-2j\le s\) the allowed interval grows to \([-993\cdot2^k,2195\cdot2^k]\). The worked example covers all widths \(j\ge282{,}798{,}907\).


## Trailing binary digits at every prime failure

[Dogwood](../dogwood/README.md) proves that the quotient \(q\) and multiplier \(k\) in Ginger's equation satisfy
\[
 v_2(d-1)=v_2(q-1)=v_2(ek-2)<(u+g)/4 .
\]
Here \(u=e-2j>0\), \(g=e+4-4h\). The first equality and bound extend to lower-side composite failures with \(g\le u\). More generally, for the positive residue \(d\equiv A\bmod 2^w\), \(0<A\le2^p,\ 4p+g\le u\), the earlier restrictions including \(A>4{,}157{,}528{,}342{,}528\) already follow when \(4w\ge u+g+4p\).


## Even widths above the midpoint

[Eustoma](../eustoma/README.md) proves the height bound for even \(j\) with \(e<2j\) whenever \(|R|\le23{,}170\), or \(|R|\le92{,}681\) if \(e\equiv3\bmod4\). Here \(R\equiv 2^{\lfloor e/2\rfloor}\pmod e\) is signed. There is no upper limit on \(e\). With \(u=2j-e\), failure requires
\[
 2^u+(1-2^{(u+1)/2}R)^2=q+ce>16e,\qquad 0<q<e,\quad c\equiv0,16\pmod{24}.
\]
The proof uses both ends of the binary expansion of \(d-1\).


## A signed residue test for all upper widths

[Foxglove](../foxglove/README.md) extends the uniform sufficient bound from 180 to **511**. For \(e<2j\) and \(|R|\le511\), the height inequality holds for either parity of \(j\). More generally, set \(u=2j-e,\ B=2^u,\ Q=B+(1-2^{(u+1)/2}R)^2\). At a failure either \(Q>8e\), or \(j\) is odd and
\[
 3u+2\le g,\qquad 6B<11R^2,\qquad 2^g<128R^6 .
\]
For \(e\equiv1\bmod4\), a failure with \(|R|\le16{,}383\) requires \(u\le27\) and \(g\le89\). The general proof uses two runs of ones in the same integer. Lean checks 5,958 additional cases for the uniform bound.


## The order at every lower width

[Gladiolus](../gladiolus/README.md) removes the hypothesis \(g\le u\) for a bound on trailing zeros. At any lower failure put \(u=e-2j,\ g=e+4-4h,\ B=2^u,\ q=(B(2^j-d)^2+1)/d\). Then
\[
 n=v_2(d-1)=v_2(|q-B-1|),\qquad n+\min(n,u)<(u+g)/2.
\]
In particular \(4n<u+g\) holds up to \(g=3u\). Above that range \(2n<g-u\). When \(q>B+1\) the proof also bounds \(v_2(d+q-B-2)\) strictly below \((u+g)/2\).


## Signed powers of two

[Hawthorn](../hawthorn/README.md) excludes exact equality of the quotient with its signed candidate for every \(|R|=2^k\), \(k\ge0\), at every width. No congruence on \(R\) is required. For \(u=|e-2j|\) the candidates are \(1+2(2^{(u-1)/2}-R)^2\) below and \(2^u+(1-2^{(u+1)/2}R)^2\) above. The upper exclusion extends to all \(|R|\) within \(2^a/32\) of \(2^a\) for \(a\ge8\). The lower exclusion extends to that interval if \(2^k\mid R,\ k\ge8,\ 2k\ge a+5\). The remaining possibility is a nonzero difference between the candidate and the quotient.


## Near multiples of a prime

[Impatiens](../impatiens/README.md) treats \(e=pr\) with \(p\) prime and \(r=A(p-1)+2k+1\le4p,\ A\ge0,\ k\ge1\). With \(u=|e-2j|\), a lower failure needs \(\max(2u,4k+2,u+g)\ge s+4\). An upper failure needs \(2g+4k\ge s+10\). The five cases give stronger constants for specific residues of \(p\) and parities of \(A\). In particular, if \(e=p(2p+5)\), the height estimate holds at lower widths with \(u\le15\) and \(2u\le s+3\).


## Two families of excluded squares

[Jonquil](../jonquil/README.md) proves that at any upper failure, writing \(u=2j-e\) and \(q=((2^j-d)^2+2^u)/d\), we have
\[
 q\ge2^u+9,\qquad q-2^u\ne(2^v\pm1)^2\quad(v\ge0).
\]
This extends Hawthorn to all smaller \(v\) and needs no assumption on the factors of \(e\).


## Negative offsets above the central width

[Knautia](../knautia/README.md) treats \(e=pr\), \(p\) prime, \(r\le4p\), \(r+2k=A(p-1)+1\). For \(1\le k\le3\), any upper failure must have \(u=2j-e\ge17+b\) and \(e\ge2^{33+b}\). Here \(b=3\) for odd \(A\) and \(b=7,3,4,0\) for even \(A\) and \(p\equiv1,3,5,7\bmod8\), respectively. The proof gives separate bounds for all \(k\ge1\).


## Combining both sides for negative offsets

[Lupine](../lupine/README.md) gives \(\max(2u,u+g)+4k\ge s+1+b\) for any lower failure under the same factorization with \(k\ge1\), now with \(u=e-2j\). Combining both directions, for \(e=p(2p-5)\) the height estimate holds throughout \(e-4\le2j\le e+16\). If \(e<2^{33}\) the restriction \(2j\le e+16\) can be dropped.



## Small positive remainders in the lower case

[Mimosa](../mimosa/README.md) proves that a lower failure with \(d\equiv A\bmod 2^w,\ 0<A\le2^p\) requires \(u\le6p+2g+1\) or \(4w<u+g+4p\). It also requires \(\min(3w,u+w)\le3p+u+g+1\) if \(w\le u\). For prime \(e\) these bounds apply to the multiplier equation \(1+Aek\equiv3A\bmod 2^w\) for \(2w\le u+3\).


## Negative remainders modulo 15

[Nasturtium](../nasturtium/README.md) treats \(d\equiv-A\bmod 2^w,\ A\le2^p,\ 2w<u\). If \(3w>3p+u+g\), the first three full blocks in the expansion of \(d-1\) force \(15\mid A\) and \(4\mid v_2(Aq+1)\).


## At half precision

[Oxalis](../oxalis/README.md) proves \(u\le4p+g\) for every \(d\equiv-A\bmod 2^w,\ A\le2^p,\ 2w+1=u\). It also verifies a conditional obstruction for five blocks using a finite test on 14 possible residues modulo 240.


## All negative magnitudes below half precision

[Petunia](../petunia/README.md) gives \(4w\le4p+3m\) for \(d\equiv-A\bmod2^w,\ A\le2^p,\ 2w<u,\ 2m=u+g\). If \(3w>3p+2m\), then \(15\mid A\), \(16\lceil w/4\rceil\le4p+3m\) and \(8\lceil w/4\rceil+3\le u\).


## Small rational residues

[Queenflower](../queenflower/README.md) extends Starwort to all \(Pq\equiv\delta\bmod2^w\) with \(P\) odd and \(|P|,|\delta|\le2^L\). Writing \(u=2w+t\) and \(S=\lfloor w/(g+t+1)\rfloor\), the same \(324\lfloor\log_2 S\rfloor\le16888+295(L+5)\) holds. For prime exponents it also applies to \(P(3-ek)\equiv\delta\bmod2^w\).

## A cubic bound without a unit condition on the linear coefficient

[Redbud](../redbud/README.md) proves \(Q^{n+1}\mid(2^\ell-1)^3\) at the first failed coefficient test. An example needs the cube. The differences of the reduced states form an arithmetic progression modulo \(D\). If the precision \(J\) reaches \(a+226\cdot8192\ell+3\), none of its first 8192 positive shifts returns to the initial difference.


## Precision for a cubic denominator

[Salvia](../salvia/README.md) proves \(J<a+2^{26}\ell+12\) under the Redbud assumptions. A progression of 4096 differences would force all 12-bit patterns after an odd cancellation. Three overlapping binary windows rule out pattern 2634 even with a borrow.


## Separate bit bounds for rational residues

[Tuberose](../tuberose/README.md) strengthens Queenflower. For \(|P|\le2^L,\ |\delta|\le2^b,\ b\le L\) and \(Pq\equiv\delta\bmod2^w\), \(P\) odd, the bound is \(33^b S\le2^{23}(13\,500\,000+18(L-b))40^b\). Equal bit bounds give \(18\lfloor\log_2 S\rfloor\le840+5L\). For prime exponents one can replace \(q\) by \(3-ek\) in the congruence.


## Prime exponents near rational multiples of powers of two

[Uvularia](../uvularia/README.md) treats \(Ae=C2^a+c\) with odd positive \(A,C\) and \(A,C,|c|\le2^L\). If \(u\ge a+2\) or \(A\le C\), a prime failure requires \(2a+3\lfloor\log_2 a\rfloor\le u+g+4L+3\lfloor\log_2(2g+3)\rfloor+163\).


## All prime widths for the rational estimate

[Veronica](../veronica/README.md) removes the restriction on \(u\) and the ordering of \(A,C\). In the same rational neighborhood, a failure requires
\[
2a+3\lfloor\log_2 a\rfloor\le u+g+4L+3\lfloor\log_2(2g+3L+3)\rfloor+163.
\]
The missing range \(u\le a+1,\ L<a,\ a\ge2\) also satisfies \(u\le2L+g+2,\ a\le3L+g\) and \(2a+2\le u+g+4L\). The [height criterion](../veronica/VeronicaHeight.lean) uses the absolute distance \(|Ae-C2^a|\).


## A gap at the top of the quotient range

[Waterlily](../waterlily/README.md) proves \((2^m-q)^2>2^m\) on both sides of \(2j=e\), with \(2m=e+|e-2j|+4-4h\). The proof reads a binary prefix of \(d-1\) from the position of \(q\) between two scaled squares. It applies independently of the rational estimates.


## A cubic gap for the lower side

[Xylosma](../xylosma/README.md) gives \((q-W)^3>2W\) with \(W=2^{m-2}\) for \(2j\le e\). This includes every prime failure. The proof reads two nested even prefixes of \(d-1\) and uses divisibility by 15 at both lengths.


## Both endpoints on either side

[Yam](../yam/README.md) proves \(W<(q-W)^4\) and \(4W<(4W-q)^2\) together for every failure. A longer binary prefix resolves the two cases left open by the earlier residue calculation. [The combined statement](../yam/YamBounds.lean) computes \(q,m\) directly from the exponent and divisor.


## Two tests for the upper cubic bound

[Zizia](../zizia/README.md) rules out five residue pairs for the sum of two binary prefixes and a carry. This checks the finite part of the extension of the cubic gap to \(e<2j\). Aconite, Borage and Celandine supply the reduction.


## The width of a possible upper exception

[Aconite](../aconite/README.md) shows that if \(e<2j\) and \(z=q-W\) satisfies \(z^3\le2W\), then \(3u\le m+1\) and \(2^{u-1}<z\), where \(u=2j-e\). The proof finds two consecutive run lengths that would both have to be divisible by four if \(u\) exceeded the bit length of \(z\).


## Reduction to one equality

[Borage](../borage/README.md) reduces the upper cubic problem to \(u=2v-1\) and \(t+1=2^{v-1}+2^v a\), where \(z=1+2^v t\) and \(t\) is odd. The proof combines a second-order expansion of the root congruence with the first Zizia exclusion.


## The cubic gap for every width

[Celandine](../celandine/README.md) resolves the remaining equality case using two incompatible binary run lengths and the second Zizia test. [The combined theorem](../celandine/CelandineBounds.lean) gives \((q-W)^3>2W\) and \((4W-q)^2>4W\) for every failure. Quotients between these two excluded ranges remain possible under these estimates.


## The first three set bits of a smaller gap

[Delphinium](../delphinium/README.md) treats \(2j\le e\) and \(3(m-2)\le4u+5\). If \(z=q-W\) were at most \(\sqrt W\), its first three set bits, counted from position zero at the right, would occur at \(0,v,L\), with \(v\equiv0\) and \(L\equiv1\bmod4\). A second comparison of squares rules out all two-bit gaps.


## Both square bounds for the prime case

[Euphorbia](../euphorbia/README.md) rules out both parities of the quotient \(\lfloor L/v\rfloor\). For every prime failure, and more generally whenever \(2j\le e\) and \(3g\le5u+22\), this strengthens the lower gap to \((q-W)^2>W\). The [combined result](../euphorbia/EuphorbiaSquare.lean) includes the other bound \((4W-q)^2>4W\).

## A fourth bit for every lower width

[Fuchsia](../fuchsia/README.md) proves that if \(2j\le e\) and \(z^2=(q-W)^2\le W\), the first four set bits must be at \(0,v,L,L+i\), with \(v\equiv0\) and \(L\equiv i\equiv1\pmod4\). If there is a fifth bit, the next spacing is again 1 modulo 4. [The reduction](../fuchsia/FuchsiaRecord.lean) keeps the full quadratic term in \(dz\equiv1+2^u d^2\pmod W\).

## Signed differences at a binary cut

[Galanthus](../galanthus/README.md) supplies a common obstruction for the next cases. For words \(X,Y\) with runs of ones of length divisible by four, if \(f\) is odd and \(2^\ell\mid\lfloor Y/2^p\rfloor+1+f\), any exact order \(\nu_2(X+f)<\ell\) is 0 or 1 modulo 4.

## The first bit where the reciprocal changes

[Heliotrope](../heliotrope/README.md) proves that if \(d-1\) obeys the run rule, \(4\mid v\), \(v>0\), and \(k=\nu_2((1+2^v)d-1)\) is not divisible by four, then \(\lfloor k/v\rfloor\) is even. The theorem gives an exact factorization and an odd legal word above bit \(k-1\), also when \(k<v\).

## Equal exponents are impossible

[Ixia](../ixia/README.md) excludes \(u=L\) under the four-bit hypotheses. Thus the order of \((1+2^v)d-1\) must equal \(\min(u,L)\).

## The order of the quadratic correction

[Joyweed](../joyweed/README.md) excludes \(u>L\), so the only ordering left for a small gap is \(u<L\). The proof cuts the binary word for \(d-1\) twice and compares residues of the exact orders after each division.

## Both square bounds for every lower width

[Kunzea](../kunzea/README.md) handles the early quadratic correction, including the two possible leading cancellations. The [combined bound](../kunzea/KunzeaSquare.lean) is
\[
 2j\le e \quad\Longrightarrow\quad W<(q-W)^2,\qquad 4W<(4W-q)^2 .
\]
This includes the remaining composite exponents on this side. The interior interval and the main height inequality remain open.

## Controlling a second prefix

[Lilac](../lilac/README.md) bounds the rounding error in a second square comparison by \(5/4\). It also excludes sums from 71 through 74 modulo 240 for two prefixes with four bits of room at the same cut. These are tools for the side \(e<2j\).

## A problem in two integers

[Mallow](../mallow/README.md) shows that on the upper side a small gap would force the shifted prefix conditions for both \(x=2^n-z\) and a second integer \(T\) within \(5/4\) below \(z^2/2^{n+1}\). The bit length \(n\) of \(z\) is even, and \(x\) is an odd multiple of 15.

## The leading scale of the remainder

[Nicotiana](../nicotiana/README.md) forces \(T+x=N/2+F\) with \(0<F<K^2/(2N)\), where \(N=2^n\) and \(K=2^k\) is the first power of two above \(x\). The exponent difference \(n-k\) is at least 5 and congruent to 1 modulo 4.

## The second leading scale

[Ostara](../ostara/README.md) shows that \(y=K-x\) and the next power of two \(J>y\) satisfy \(11J<16y\), with \(J\ge4Q\) for \(Q=K^2/(2N)\). The two constraints use the same prefix conditions at different positions.

## The two square bounds hold at every width

[Pansy](../pansy/README.md) places the final carry in a range of four forbidden residues. [The combined theorem](../pansy/PansyBounds.lean) proves
\[
                 (q-W)^2>W,\qquad (4W-q)^2>4W
\]
for **every** restricted failure, on either side of \(e=2j\). The interior interval \(W+\sqrt W<q<4W-2\sqrt W\) remains.

## Interior centers

[Quamoclit](../quamoclit/README.md) turns a small difference between scaled \(q\) and a center into an exact sequence of binary prefixes of \(d-1\). A single strict comparison determines the last prefix. All earlier prefixes follow by division. The proof applies to either side of each center.

[Rhubarb](../rhubarb/README.md) excludes \((4q-9W)^2\le36W\) for every restricted failure with \(w=m-2\ge3\). Only seven pairs of residues pass the two-bit test. None agrees with the quotient phase.

[Scilla](../scilla/README.md) excludes \(16(q-U)^2\le q+U\) with \(U=49W/16\) for \(w\ge5\). Using two consecutive prefixes leaves only one possible pair of residues modulo 480 and seven. It violates the phase constraint modulo 15.

[Tilia](../tilia/README.md) proves a family of exclusions at \(U=(2-2^{-a})^2 W\) for \(2a<w\). Two repetitions of the prefix pattern force \(15\mid V\), which is possible only for even \(a\) and \(q\equiv3W\pmod{15}\). Outside that phase \(2^{2(a+1)}(q-U)^2>2(q+U)\).

## Translating the gaps into binary run lengths

[Urena](../urena/README.md) shows that \(a\) extra zeros after the mandatory zero followed by \(b\) ones require \(2a<w+2\). With \(C=1\) or \(2\) chosen to make \(U=C(2-2^{-a})^2W\) integral, we have \(0<2^{a+b}(Cq-U)\le4CW\).

[Verbascum](../verbascum/README.md) shows \(2b\le m\) unless \(2a<w\), \(a\) is even and at least four, and \(q\equiv3W\bmod15\). This includes the narrow cases \(w=2a\) and \(w=2a-1\) without exceptions.

## A quadratic congruence for signed binary coefficients

[Wallwort](../wallwort/README.md) reduces the set of nonzero coefficients until every nonempty subsum is nonzero. The reduced sum still obeys the earlier gap restrictions and a quadratic congruence with explicit coefficient bounds.

[Ximenia](../ximenia/README.md) proves that two nonzero groups of terms cannot have all their ordered cross products isolated from the rest of the expansion by sufficiently wide empty intervals.

[Yacon](../yacon/README.md) gives a local constraint for the reduced support. Every sufficiently wide interval \([H+T,H+3T)\) following a mark \(H\) contains another mark or a sum of two earlier marks, provided \(3T\le H\) and \(H+3T\le j-h\).

[Zantedeschia](../zantedeschia/README.md) gives a count in each initial interval. Put \(R=u+3s+2p+8\). For \(B=28R\cdot4^k\le j-h\) and \(4^J\ge7\lceil(k+2)/2\rceil\), at least \((k+2)^2/(2(J+2))\) signed positions are below \(B\).

[Abelia](../abelia/README.md) gives a global lower bound if \(p\le s\). With \(t=\lfloor\log_2 s\rfloor\) and \(J=\lfloor t/2\rfloor+1\), the support size \(r\) satisfies
\[
  s\le11+\lfloor\log_2 g\rfloor+4\lfloor\sqrt{2(J+2)r}\rfloor .
\]
In particular \(s^2\le40tr\) for \(s\ge128\).

[Acanthus](../acanthus/README.md) proves both Abelia inequalities for the number \(r\) of mismatches between bits \(p\) places apart in the low \(j-h\) bits of \(D,d-1,d\), for every \(1\le p\le s\). This includes adjacent changes.

[Balsam](../balsam/README.md) gives a comparison of leading squares for the reflected argument. It excludes a small residue of the quadratic polynomial after subtracting a nonzero multiple of a high power of two, under explicit scale conditions.

[Camas](../camas/README.md) constructs the forbidden small residue from two gaps in the upper part of the signed expansion. This is the arithmetic step for the reflected support.

[Datura](../datura/README.md) proves the same count below \(B\) from each end separately. When \(2B\le L\) the sets are disjoint, so \((k+2)^2\le(J+2)r\).


[Echinacea](../echinacea/README.md) applies the two counts to signed coefficients of size at most \(2^p\) and to mismatches at any shift \(p\ge1\) in the low \(L\) bits of \(D,d-1,d\). For \(p^2\le2^ve\), we have \(s\le15+v+\lfloor\log_2 g\rfloor+4\lfloor\sqrt{(J+2)r}\rfloor\), with 13 in place of \(15+v\) if \(p\le s\). For \(p^2\le e\) and \(s\ge128\), this gives \(s^2\le20tr\).

[Figwort](../figwort/README.md) turns any partition into independently periodic segments into a signed representation with at most one mark per internal boundary. A common multiple of their \(2^q-1\) factors suffices.

[Gentian](../gentian/README.md) gives \(s^2\le32tm\) for \(s\ge128\) if each piece has its own period at most \(\sqrt e\), with \(m\) internal boundaries. The coefficient drops to 20 for a common odd multiplier of exponent budget at most \(\sqrt e\).

## Where the width can approach its limit

[Hellebore](../hellebore/README.md) returns to the terminal recurrence. Write \(\Delta=(3e+2u)g-2u^2\) for the width slack. If \(u>2g\), then \(e=2j+u\), and \(u|3e-ku|<2\Delta\) for \(k-6\lfloor j/u\rfloor\in\{4,5,7,8\}\). This locates the fractional part of \(j/u\) within \(\Delta/(3u^2)\) of \(1/6,1/3,2/3\) or \(5/6\).


[Iberis](../iberis/README.md) counts exponents \(e\le N\) admitting a failure with \(\Delta\le Bu\). With \(t=\lfloor\log_2 N\rfloor\), the count \(P\) satisfies \(P\le4B+8B^2t\lfloor\sqrt{2Nt}\rfloor\), so \(P^6\le2^{27}t^9N^5\) when \(N\ge2,\ B^6\le N\). This includes composite exponents.


[Jaborosa](../jaborosa/README.md) proves \(u\le3m+2\) and the terminal congruence \(Ta^2\equiv1\pmod{15}\) when \(3u^2\ge(4e+u)g\) and \(4m\ge u\), for \(w=j\bmod u\) and \(m=\min(w,u-w)\).


[Kalanchoe](../kalanchoe/README.md) checks the recurrence and both terminal orientations modulo 15. Of 384 rows only eight pass the terminal residue test, all on the right with \(j\equiv3\bmod4,\ n\equiv5\bmod6\).


[Lobelia](../lobelia/README.md) proves that \(3u^2\ge(4e+u)g\) with \(w=j\bmod u\) in the middle half forces \(2w>u,\ 3w\le2u+2,\ j\equiv3\bmod4,\ \lfloor j/u\rfloor\equiv5\bmod6\). In particular the tighter bound \(3u^2<(4e+u)g\) holds throughout \(u/4\le w\le u/2\).


[Muscari](../muscari/README.md) tracks the savings over all \(n-1\) full steps after the first, where \(n=\lfloor j/u\rfloor\) and \(u>2g\). Take \(P,Q>0\) with either \(Pq\le Q2^k\) or \((P,Q)=(2^g,2^g-1)\), where \(2k=u+g\). If \(2^r Q^{n-1}\le P^{n-1}\) then **\(2u^2+12ur<(3e+u)g\)**. This applies to every terminal phase.


[Nigella](../nigella/README.md) puts \(E=(3e+u)g-2u^2+12u\). For \(u>2g\), **\(5e<(2^g-1)E\)** and **\(5e(2^k-q)<2^k E\)**. If \(2(2^j-d)<3\cdot2^{j-h}\), then \(2u^2+9e<(3e+u)g+51u\), strengthened for \(k\ge9\) to \(10u^2+54e<5(3e+u)g+318u\).


[Orlaya](../orlaya/README.md) shows that if \(u>2g,\ a\le j-h,\ 2^{a+1}E\le5e\), then **every \(2^i(2^h-2)+1\) for \(0\le i\le a\) is prime**. When \(a+2\le h\), every power of two at most \(a+2\) divides \(h-1\).


[Plumeria](../plumeria/README.md) gives **\(32E\le5e\Rightarrow h\equiv1\bmod12,\ g\equiv1\bmod6\)** for every width. The prime chain through index 21 forces \(1260\mid h-1\) when \(h\ge5,\ h\equiv1\bmod4\).


[Quassia](../quassia/README.md) determines \(g\) from \(e\) alone for \(s\ge128,\ \Delta\le Bu,\ B^6\le e\). Put \(a=\lfloor(2s-21-3(1+\lfloor\log_2 s\rfloor))/6\rfloor\), and let \(Z\) be the largest power of two at most \(a+2\). Then **\(g=e\bmod(1260Z)\)** with \(\lfloor s/4\rfloor+4\le a+4\le g\le s-12\). The \(a+1\) prime labels are required as well.


[Reseda](../reseda/README.md) keeps \(X+d^N\equiv0\bmod 2^w\) for the same terminal coordinates that satisfy the weighted bound. Here \(N=\lfloor j/u\rfloor+1\), \(w=j\bmod u\), and \(Ng-2r\ge2N\).


[Sedum](../sedum/README.md) puts \(l=v_2(d-1),\ w=j\bmod u,\ m=\min(w,u-w)\). If \(l\le m,\ l<u-2m\), then **\(2u(l+m+2r)+2wg<(e+u)g\)** for every permitted saving \(r\) on the lower side.


[Torenia](../torenia/README.md) proves that a violation of the proposed combined bound \(2u^2+4ul+12ur<(3e+u)g\) at \(u>2g\) would require \(3e<2u^2,\ 45s<u,\ V+m<u,\ A<m\), where \(V=Ng-2r\).


[Uncinia](../uncinia/README.md) reduces the central range \(u\le3m+2\) of the proposed estimate to \(T=1\) and \(u=2m+l\). The reverse congruence is available modulo a power of two larger than \(3N(a+1)+N2^l\).


[Vinca](../vinca/README.md) excludes the whole central range \(u\le3m+2\) for a violation of the combined bound. A first-order expansion gives a congruence whose two sides are too small and cannot be equal.


[Watsonia](../watsonia/README.md) shows that only the right orientation with \(a=1\) is left. It would require \(6m<u+g,\ u<10m\) and \(2^m<T<2^{3m}\) with odd \(T\).


[Xylopia](../xylopia/README.md) retains both \(d^N+2^m T\equiv1\) and \(T\equiv d^{2N+1}\) modulo \(P^4\), with \(P=2^{m-\lfloor s/2\rfloor}\) dividing \(d-1\).


[Ypsilandra](../ypsilandra/README.md) eliminates \(d-1\) at cubic order using a single polynomial identity. It keeps a factor of 12 throughout to avoid division modulo a power of two.


[Zauschneria](../zauschneria/README.md) finishes the weighted bound \(2u^2+4u\,\nu_2(d-1)+12ur<(3e+u)g\) for every \(u>2g\) and every admissible [Muscari](../muscari/README.md) saving. The cubic expression would have to be strictly between zero and the modulus dividing it.


[Azalea](../azalea/README.md) proves \(2u^2+4u\,\nu_2(d-1)<(3e+u)g\) at every width. It also gives the combined form with the extra \(12ur\) term when \(u>2g\).


[Begonia](../begonia/README.md) gives \(u^2+4ur<e(g+p)+u\max(g,p)\) when \(u>2g,\ 4t\ge u\), and \(dB\equiv z\bmod 2^t\) with \(0<B<z\le2^p\). This applies in particular to positive integer residues greater than one.


[Cleome](../cleome/README.md) proves \(\lfloor j/u\rfloor+1>g\) and \(2ug<e\) on the lower side. This lets the long-residue estimate take the same form proposed for short samples.


[Draba](../draba/README.md) reduces the proposed short-sample bound to the central range \(u\le3m+2\), with \(V-m+(2N+1)p\le\min(t,u-2m)\). This is a reduction. The shorter samples still need a norm argument.


[Echium](../echium/README.md) turns the norm congruence into an exact equality. Any remaining violation with \(0<B<z\le2^p\) and \(dB\equiv z\bmod 2^t\) forces \(w+m=u\) and \(TB^{2N+1}=z^{2N+1}\).


[Fritillaria](../fritillaria/README.md) proves \(2u^2+u\min(4t,u)+12ur<(3e+u)g+4u(2N+1)p\) for \(u>2g,\ 0<B<z\le2^p,\ dB\equiv z\bmod 2^t,\ B\nmid z\). An integer violation with \(B=1\) would force \(d\) and \(z\) to agree in exactly \(u-2m\) low bits.


[Gypsophila](../gypsophila/README.md) gives \(4v<u\) and the congruence \((2N+1)z^{4N}(az^N-1)\equiv N2^v\bmod 2^{\min(m,2v)}\) in the integer branch, where \(v=u-2m\). It comes from raising the scaled norm to the power \(N\) and expanding at 1.


[Hippeastrum](../hippeastrum/README.md) proves the bound at every length \(t\). For \(u>2g,\ N=\lfloor j/u\rfloor+1,\ d\equiv z\bmod 2^t,\ 1<z\le2^p\), every permitted saving \(r\) satisfies **\(2u^2+u\min(4t,u)+12ur<(3e+u)g+4u(2N+1)p\)**. In the shorter range \(4t\le u\) the net improvement over the estimate without a residue term is \(4u(t-(2N+1)p)\).


[Indigofera](../indigofera/README.md) combines all \(0<B<z\le2^p\) with \(dB\equiv z\bmod 2^t\), and separately every \(d\bmod 2^t\le2^p\). For \(u>2g\) the bound is \(2u^2+u\min(4t,u)+12ur<(3e+u)g+4u(2N+1)p\) without a coprimality requirement. This also gives lower bounds on the value of a binary suffix.


[Jasione](../jasione/README.md) generalizes the two [Endive](../endive/README.md) prefix tests to all depths \(8\le k\le\min(m,j-h)\). The two coordinates must obey two quadratic inequalities and two modular restrictions at every step.


[Kaempferia](../kaempferia/README.md) certifies three finite prefix searches in Lean. All three \(T=9\) roots disappear at depth 17. The \(T=3,\ n_8=71\) root disappears at depth 27, or at depth 25 if \(m=25\) by parity.


[Leucadendron](../leucadendron/README.md) **excludes \(2e-4h-2j=12\)** in every upper failure. Below 14 the remaining values are 10 for \(e\equiv1\bmod4\), and 0 or 8 for \(e\equiv3\bmod4\). All three require \(64(2^j-d)<65\cdot2^{j-h}\).


[Monarda](../monarda/README.md) proves that if \(2e-4h-2j<14\) on the upper side, then \((2^j-d)/2^{j-h}-1\) begins with \(a\ge8\) zeros after the binary point and \(4\mid a\). It also determines the first quotient and a second prefix modulo 15.


[Nymphaea](../nymphaea/README.md) adds five prime divisibility checks and two square tests to the paired prefix argument. At the last available depth \(m\), the expression \(q^2+2^{m+2h}q-2^{u+2}\) must be a square modulo 7 and 31.


[Oenothera](../oenothera/README.md) checks the six combinations \(T\in\{3,7,8\},\ a\in\{8,12\}\) in the Lean kernel, including all possible early terminations. No paired prefix survives to depth 50.


[Pachira](../pachira/README.md) checks that every relevant upper failure follows a path in the finite tests. Thus if \(2e-4h-2j<14\), the number \((2^j-d)/2^{j-h}-1\) starts with **at least sixteen zero bits** after the binary point, and their count is divisible by four.


[Quillaja](../quillaja/README.md) proves **\(e\ge2^{46}\)** at every upper-side failure with \(2e-4h-2j<14\). The square lower bound and the leading zeros force \(m\ge2a\), hence \(\lfloor\log_2 e\rfloor\ge2a+14\).


[Rhodora](../rhodora/README.md) proves that the excess \(U_i\) of the high prefix at \(a+i\) and the excess \(V_i\) of the quotient prefix one bit later satisfy \(U_i\le V_i\le U_i+1\) at every depth \(0\le i<a\).


[Stephanotis](../stephanotis/README.md) gives the two residue tests on the excesses and proves \(11\nmid V_i+1\) throughout \(0\le i<a\).


[Trillium](../trillium/README.md) forces \(h\equiv1\pmod{60}\), \(60\mid a\) and **\(e\ge2^{134}\)** for all three upper gaps below 14. Sparse tests through depth 13 fix nine digits, leaving only one of the 225 candidate residue pairs.


[Urtica](../urtica/README.md) proves that after \(b\) ones in the low excess word, with \(4\mid b,\ b+9<a\), either four more ones or eight zeros follow.


[Vaccinium](../vaccinium/README.md) eliminates the zero alternative at each needed step using 11 and 13, forcing \(V_{28}=2^{28}-1\) and \(U_{27}=2^{27}-1\).


[Weigela](../weigela/README.md) proves **\(e\ge2^{2534}\)** and **\(h\equiv1\pmod{1260}\)** in every upper-side failure with gap below 14. Tests at primes 19, 29 and 127 force divisibility of \(a,h-1\) by 18 and 28 in addition to 60.


[Xanthosoma](../xanthosoma/README.md) verifies six finite searches for upper gaps 14, 16, 20 and 22 with an endpoint test valid even for words shorter than the cutoff.


[Yushania](../yushania/README.md) excludes **14 and 22** for every upper-side failure. The remaining gaps below 24 are 10, 18, 20 if \(e\equiv1\pmod4\), and 0, 8, 16, 18 if \(e\equiv3\pmod4\). Below 16, **\(e\ge2^{2534}\)** and \(h\equiv1\pmod{1260}\) are necessary.


[Zabelia](../zabelia/README.md) uses Scilla's square bound to rule out early termination and reduces the gap-18 case at \(e\equiv3\) and the gap-20 case at \(e\equiv1\) modulo four to two pairs at depth 18.


[Allium](../allium/README.md) proves a repeating list of offset pairs. At every step after depth 18 the quotient offset remains at most seven.


[Boronia](../boronia/README.md) excludes gap 20 and restricts gap 18 to \(e\equiv1\pmod4\). If \(e<2^{2534}\), the only upper gaps below 24 are **18** for \(e\equiv1\pmod4\) and **16** for \(e\equiv3\pmod4\).


[Camassia](../camassia/README.md) reduces gaps 16 and 18 to a prefix at depth 24 with N equal to 256 and 512 respectively, or a prefix at depth 56 with N equal to 961 for gap 16 alone.


[Doronicum](../doronicum/README.md) proves that gap 18 requires e ≥ 2²⁵⁴³ and h ≡ 1 modulo 1260. Below e = 2²⁵³⁴ the only remaining gap below 24 is 16, with N = 961.


[Euonymus](../euonymus/README.md) uses the square condition at 13 to force departure from the N = 961 prefix. The last exact depth is a multiple of four, and h modulo 60 is 1, 13 or 37.


[Fothergilla](../fothergilla/README.md) proves the first 49 digits following departure are ones, with only two pairs of residues possible. A second kernel search extends the run to 297 ones under the stated additional hypotheses.


[Gaultheria](../gaultheria/README.md) eliminates the N = 961 branch. Every upper gap below 24 requires e ≥ 2²⁵³⁴ and h ≡ 1 modulo 1260. At gap 16 the exponent must be at least 2²⁵⁴².


[Hebe](../hebe/README.md) strengthens all five upper gaps δ below 24 at once. The height h is 1 modulo 68,049,921,139,200 and ⌊log₂ e⌋ ≥ 136,099,842,278,414 + δ/2. The argument forces a 535-bit prefix and uses fifteen modular tests.


[Ilex](../ilex/README.md) proves the first change in the low prefix must be followed by at least 527 zeros. This makes both a and h−1 divisible by 2¹³⁰. With J = 132,910,002,225 · 2¹³⁰, every upper gap δ below 24 requires h ≡ 1 modulo J and ⌊log₂ e⌋ ≥ 2J + 14 + δ/2.


[Juncus](../juncus/README.md) proves that every aligned pair of 60-bit blocks with one further bit available consists of all zeros on one side and all ones on the other. The lengths of runs of ones between zero strings obey a divisibility test for arbitrary odd primes with 2 as a primitive root.


[Kolkwitzia](../kolkwitzia/README.md) proves that every restricted upper failure with δ below 24 forces a positive multiple r of T = 2528760948139150268710991174144187693300 with 130000000000r + 2534 ≤ ⌊log₂ e⌋. For every odd prime p ≤ 60000000000r + 2 with 2 a primitive root, p−1 divides r. A descent through alternating runs guarantees the two long strings of zeros required in Juncus. Excluding all such r remains open.


[Lavatera](../lavatera/README.md) excludes the five remaining upper gaps 0, 8, 10, 16 and 18. Every failure with e < 2j therefore satisfies **4h + 2j + 24 ≤ 2e**. Coupled suffixes of d−1 and ⌊(d−1)/2ᵘ⌋ must pass four tests at every bit. Lean eliminates all 25 phases of the five rows within 27 bits. This supersedes the earlier conditional bounds below 24 and uses no prime-distribution conjecture.


[Malva](../malva/README.md) proves a lower bound at every upper failure. For δ = 2e−4h−2j and k = 4⌊(δ+16)/8⌋+1, **δ ≥ 24 and (2ᵏ+1)·2ʲ⁻ʰ ≤ 2ᵏ(2ʲ−d)**. In particular (2ʲ−d)/2ʲ⁻ʰ ≥ 1+2⁻²¹ at gap 24. The 66-bit suffix test needs only 290 phases regardless of the size of δ. Nemesia subsequently excluded gap 24.


[Nemesia](../nemesia/README.md) raises the lower bound on δ = 2e−4h−2j to **30** for an upper-side failure. The paired prefix search through depth 73 leaves five values of N. Each fails an 82-bit suffix test for every residue of d modulo 11.


[Olearia](../olearia/README.md) rules out the seven even gaps from 30 to 42 in the upper case, giving **δ ≥ 44**. At each starting depth two adjacent lower prefixes suffice. Of 35 possible quotients, 34 fail the suffix check and one forces a forbidden multiple of 13.


[Pavonia](../pavonia/README.md) bounds both ends of the normalized difference on every upper failure. With δ = 2e−4h−2j, t = δ/2+3, a = t−11 and k = 4⌊(δ+16)/8⌋+1, **1+2⁻ᵏ ≤ (2ʲ−d)/2ʲ⁻ʰ < 2−2⁻ᵃ**. The exponent t−11 improves to ⌊t/2⌋ outside the exceptional residues given in the proof.


[Quisqualis](../quisqualis/README.md) strengthens the uniform upper bound on the normalized difference. If t = δ/2+3, the exponent a is now the minimum of t−11, max(t−25,⌊(t+10)/2⌋), max(t−48,⌊(t+16)/2⌋) and max(t−53,⌊(t+26)/2⌋). For **t ≥ 131** this gives **a = t−53**. The proof uses forced doubling of three binary prefixes, a sharp inequality at the last depth, and exclusions modulo 2,145, 40,755 and 1,181,895.


[Ruellia](../ruellia/README.md) proves **β < 2−2⁻ᵃ for a = ⌊t/2⌋** in every remaining upper-side case. A second square comparison forces an exact equality at the last depth. A later prefix then violates the residue test modulo 15. This removes both exceptions in Pavonia and improves the uniform upper bound at gap 44 from 2−2⁻¹⁴ to 2−2⁻¹². Gap 44 and the interior of the interval remain open.

## Checking the work

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. [Kerria](../kerria/README.md) explains how to rebuild seven modules missing from the local Mathlib cache. Each stage has a guide, Lean sources, axiom reports, independent arithmetic checks and a replay script. The work since Basil was checked twice by stage, using prebuilt portable dependencies and prebuilt original project dependencies. The cumulative archive also provides a script for rebuilding the portable chain. A full project rebuild was not run.
