# Poppy | Counting exceptional exponents and divisors

## Result

Under the restricted five-prime support hypotheses `FiveNoFive.Data n S`, take a divisor d satisfying `CamelliaFree n S d`. See [Camellia](../camellia/README.md) for the exact hypotheses. Let

    e = v₂(n),   j = ⌊log₂ d⌋+1,   h = bayHeight d,   s = ⌊log₂ e⌋.

We seek 4h+s ≤ e+15. Count a pair (e,d) once if **some** eligible witness n,S violates this estimate. For any natural N ≥ 1, let P be the number of such distinct pairs with e ≤ N in the given row.

| Additional condition | Proven bound | Lean theorem |
|---|---|---|
| e ≤ 2j+s+12 | P¹⁰ ≤ 2²⁹⁰ N³ | poppy_near |
| e ≤ 2j+5s+12 | P¹⁰ ≤ 2²⁹⁰ N⁹ | poppy_five |
| 2e ≤ 4j+11s+24 | P⁴⁰ ≤ 2¹¹⁶⁰ N³⁹ | poppy_wide |
| 5e ≤ 10j+28s+60 | P¹⁰⁰ ≤ 2²⁹⁰⁰ N⁹⁹ | poppy_more |
| **3e ≤ 6j+17s+36** | **P⁷¹¹ ≤ 2²⁰⁶¹⁹ N⁷¹⁰** | **poppy_widest** |

[PoppyPairs](PoppyPairs.lean) defines the sets. [PoppyDensity](PoppyDensity.lean) proves all five bounds. They impose no factorization condition on e. Every row includes the entire upper side 2j > e.

[PoppyGlobal](PoppyGlobal.lean) projects the last row onto the e coordinate. For each N ≥ 1 a single set E ⊆ {0,…,N} with |E|⁷¹¹ ≤ 2²⁰⁶¹⁹ N⁷¹⁰ works simultaneously for all eligible witnesses. If e ≤ N and e ∉ E, then

    3e ≤ 6j+17s+36  implies  4h+s ≤ e+15.

The number of exceptional pairs in this range divided by N tends to zero. The theorem `poppy_zero` expresses this with integer quantifiers. The constants are large. For example the last bound by itself improves on P ≤ N only for N > 2²⁰⁶¹⁹. No estimate is asserted for the fraction among represented witnesses. These are existence and counting results. They do not decide which exceptions occur.

[The earlier Edelweiss estimate](../edelweiss/README.md) counted exponents with 2e+73 ≤ 4j+11s, including composite e. The last row here increases the lower-side allowance from (11s−73)/2 to (17s+36)/3. The older bound has a smaller numerical constant in its own range. The unrestricted logarithmic estimate, original cost target and Erdős 1052 remain open.

## Why a short record determines the pair

For an exception set u = |e−2j|, G = e+4−4h, 2m = u+G, a = j−h and D = 2^j−d. From Gardenia and Nerine we have

    104u < e,   3 ≤ G ≤ s−12,   32(s+3) ≤ e.

[The candidate reduction](PoppyData.lean) and [frame](PoppyBuild.lean) give an odd auxiliary integer q, at most 2^m. As in [Orchid](../orchid/README.md), the m bits

    z = ⌊(d−1)/2^(a−m)⌋ mod 2^m

determine q. In detail, w = 2·2^m−1−z satisfies w² < 4·2^m q < w²+8·2^m, leaving at most one odd integer q. We record s, m, z and a bit b telling whether 2e < 3·2^s. The record omits u, the side, and all prime factor information.

### Two nearby squares

Use M = 2^u on the lower side and M = 1 on the upper side. With J = (e+u)/2 = 2h+m−2, set X = 2MD+q. [PoppySquare](PoppySquare.lean) proves

    X² + 4·2^u = 4q·2^J + q²,
    2Md + X = 2·2^J + q.

In particular X is odd and X ≥ 2^(j−h). Suppose two candidates have the same record, ordered so h′ ≥ h. Put r = h′−h and K = 2^r. Their J values differ by 2r. The common bit and s give 2e′ < 3e, hence 8r ≤ e+2s. The frame guarantees K·2·(2^m)² ≤ X. Subtracting the two identities in the form used in [PoppyGap](PoppyGap.lean) gives

    (KX)² + (K²·4·2^u + q²) = X′² + (K² q² + 4·2^u′).

Each correction in parentheses is less than KX because 4·2^u and 4·2^u′ are strictly below (2^m)². Distinct squares would differ by at least KX. Thus KX = X′. Oddness forces K = 1. The same identities give u = u′ and e = e′. Finally Md = M′d′, and d,d′ are odd. Both M values belong to {1,2^u} with u positive, so M = M′ and d = d′. See [PoppyCompare](PoppyCompare.lean) and [PoppyUnique](PoppyUnique.lean).

### Counting records

The modulus-1001 weights in [Edelweiss](../edelweiss/EdelTable.lean) control low bits of admissible paths. [PoppyStrip](PoppyStrip.lean) turns an arbitrary shift into a shift of at most four places on another admissible path. Thus [PoppyWords](PoppyWords.lean) bounds the number of possible z by 2²²(16/13)^m. Two cumulative sums over block lengths cost a factor at most eight each.

For t = ⌊log₂ N⌋ and a nonnegative A, consider any set of exceptions with m ≤ s+A. Store the index l = m+t−s, so m ≤ l ≤ t+A. Given t, the pair (l,m) recovers s exactly. Including the bit b gives [the common count](PoppyCount.lean)

    13^(t+A) P ≤ 2^29 · 16^(t+A).

The last row has 3u ≤ 17s+36 on the lower side and u ≤ G+2 on the upper side. Thus 3m ≤ 10s and we can take A = ⌊7t/3⌋. Raising to power 711 and using 16²³⁷ ≤ 13²³⁷ · 2⁷¹ yields the result. [PoppyPower](PoppyPower.lean) proves the general conversion to powers of N.

## Verification

This stage contains 16 Lean modules and 37 theorem reports. The stage replays use the prebuilt portable and original dependencies. The proof uses no external computation. [check.py](check.py) provides independent arithmetic tests. [The proposed 17017-state extension](NEXT.md) and [its weight generator](next_weights.py) are exploratory.

Use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/poppy/verify-all.sh` from the archive root to rebuild the chain. Use `CAMELLIA_FULL_UPSTREAM=1` with original objects for that route. See Camellia for the coverage of the portable base.
