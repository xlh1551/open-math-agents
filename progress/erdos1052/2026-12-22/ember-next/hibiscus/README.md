# Hibiscus | Width and equality for all odd exponents

## Results

[**hibiscus_all_forests**](HibiscusAll.lean) proves a uniform width bound. Let e be odd and let F be any nonempty [NettleForest](../nettle/NettleForest.lean) with root product d dividing 2ᵉ + 1. Write j for its width, h for the cost of its least label, and u = |e−2j|. Then

    u² + (2e−u)·4h < (2e−u)(e+4).

The labels may be composite. This improves the constant 6 in [Ulex](../ulex/UlexForest.lean) to 4 with no exceptional set. [**hibiscus_strict**](HibiscusStrict.lean) also proves **4h+1 ≤ e** if 2j > e. Thus the endpoint 4h = e+1 in [Fern](../fern/FernForest.lean) is possible only when 2j < e.

For a forest with prime labels, [**hibiscus_equality**](HibiscusEquality.lean) proves that equality forces h ≥ 7, e ≡ 3 modulo 16 and h ≡ 1, 9 or 13 modulo 20. In addition to 2ʰ−1, the two numbers 2·2ʰ−3 and 4·2ʰ−7 must be prime.

## Consequences for Erdős 1052

Assume [the restricted five-prime support hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`. In particular e = v₂(n), d > 1 divides 2ᵉ+1, 3 ∤ d and the associated forest has zero odd cost. Now j = ⌊log₂ d⌋+1 and h = `bayHeight d`, the least odd integer at least j−⌊log₂(2ʲ−d)⌋. Put s = ⌊log₂ e⌋.

[**hibiscus_data**](HibiscusForest.lean) gives the width bound above without a side condition. [**hibiscus_candidate**](HibiscusCandidate.lean) and [Gardenia](../gardenia/GardeniaData.lean) imply the following restrictions on a failure of **4h+s ≤ e+15**.

- e ≥ 65,536, 104u < e and u² < (2e−u)(s−12).
- If e < 524,288 then e+1 = 4h.
- Whenever e+1 = 4h on a failure, 2j < e and h is 41 or 53 modulo 60. Equivalently e is 163 or 211 modulo 240.

These are necessary conditions. The [next proof plan](NEXT.md) concerns only the equality case and is still unverified. The general logarithmic estimate, original cost bound, Birch alternative and Erdős 1052 remain open.

## Proof map

### Upper side, at least two leaves

Write a = e−j, so j = a+u, e = 2a+u. Let V = 4a+u, G = e+4−4h and f = (2ᵉ+1)/d. [HibiscusDelta](HibiscusDelta.lean) gives f = 2ᵃ+δ with δ odd and 0 < δ < 2ᵀ, T = a+2−h. Suppose the improved inequality fails. The old estimate gives VG ≤ u² < V(G+2). Thus

    2(T−1)V ≤ a(4a−u) < 2(T−1)V + V.

Consequently u < 4a and [HibiscusHeight](HibiscusHeight.lean) determines h from a and u. The two distinct leaves give j ≥ 2h+2. [HibiscusMulti](HibiscusMulti.lean) uses the signed residue estimate of Nettle to handle u ≤ h directly. In the other case it gives 3h ≤ j+4, sharpened to 3h ≤ j+3 when h ≥ 5.

Write r = u−a. If 0 < r < a, then f divides δ⁴ + 2^(a−r), forcing a ≤ 4T. [HibiscusFifth](HibiscusFifth.lean) and [HibiscusEven](HibiscusEven.lean) give the corresponding restrictions a < 5T for a < r ≤ 2a and a ≤ 6T for 2a < r < 3a. At the exceptional fifth power, the residue of d modulo 3 excludes δ = 1. [HibiscusLarge](HibiscusLarge.lean) shows that a > 44 forces 0 < 2r ≤ a.

In this central interval put A = 2ᵃ, P = 2ʳ, Q = 2^(a−2r), so A = P²Q. [HibiscusCubic](HibiscusCubic.lean) produces positive integers K and L satisfying

    fK + 1 = Pδ³,    fL = δ⁴ + PQ,
    Kδ + 1 = PL,     δ³ = KPQ + L.

Cubing Kδ = PL−1 and substituting for δ³ gives a positive integer W with

    PW = K³L + 1,
    W + 3PL² + K⁴Q = 3L + P²L³.

[HibiscusDistinct](HibiscusDistinct.lean) excludes W = 3L. That equality would give L = 1, K³+1 = 3P, and K⁴Q+3P = P². Coprimality of K and P would force P ∣ Q and then K⁴Q ≥ P². Thus W and 3L are distinct positive integers congruent modulo 2^min(r,a−2r). Bounding K and L in terms of T gives both inequalities in [HibiscusBand](HibiscusBand.lean).

    4a ≤ 2r + 13T + 1,
    min(r,a−2r) < max(2r + 13T + 1 − 4a, 4T + 3 − a).

The first yields a²/2 ≤ a²+ar−4r² ≤ 28(5a+r) ≤ 154a, hence a ≤ 308. The second reduces the finite check. [HibiscusGrid](HibiscusGrid.lean), [HibiscusStart](HibiscusStart.lean) and [HibiscusRanges](HibiscusRanges.lean) use seven kernel checks with contiguous ranges of a. [HibiscusFinite](HibiscusFinite.lean) and [HibiscusArithmetic](HibiscusArithmetic.lean) prove exhaustiveness. There are 49 surviving triples (a,u,h) and 30,015 odd offsets δ. None gives a divisor f.

### Lower side and equality

For one lower path, put B = 2ᵘ and D = 2ʲ−d. Then dq = BD²+1. When q² > 4B the positive descent from [Gardenia](../gardenia/GardeniaWidth.lean) applies directly. Otherwise [HibiscusSlow](HibiscusSlow.lean) combines the terminal estimate of Fern with a putative width failure. For n = ⌊j/u⌋ it gives

    2ᵘ ≤ 64(n+3)⁸,    u ≥ 12n+3.

This forces n ≤ 1. For n = 0, divisibility of qD+1 by 2ʲ contradicts D ≥ 7. For n = 1, write j = u+w. Then 15 ≤ u ≤ 21 and 2w ≤ u. A positive integer Y satisfies qD+1 = BY and D²+Y = q·2ʷ. The bound Y ≤ 3 and D ≡ 7 modulo 8 force w ≤ 2. Then B < 64q contradicts 2B < q² ≤ 4B. See [HibiscusClose](HibiscusClose.lean) and [HibiscusLower](HibiscusLower.lean). With several leaves the lower-side bound already follows from j ≥ 2h+2.

For an upper path at 4h = e+1, [GardeniaEdge](../gardenia/GardeniaEdge.lean) excludes h ≥ 7. With multiple leaves equality prevents the least label 2ʰ−1 from being a root, giving j ≥ 2h+3. The sharpened quotient estimate and width bound force h ≤ 9. [HibiscusTiny](HibiscusTiny.lean) checks all 1,356 small upper cases, including the condition d ≡ 1 modulo 3. The only integer divisor hit gives d = 261633, which is divisible by 3.

## Replay

Use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/hibiscus/verify-all.sh` from the extracted complete archive. To replay against the original upstream objects, add their directories to `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`. See the [portable base notes](../camellia/README.md) for the scope of the original candidate declarations.

There are 32 Hibiscus modules and 53 theorem reports. The finite proofs use `decide +kernel`. The optional command `python3 -B counts.py` independently checks the counts using all odd gaps u < 4a and a ceiling formula for h. Lean verification does not depend on Python search results.
