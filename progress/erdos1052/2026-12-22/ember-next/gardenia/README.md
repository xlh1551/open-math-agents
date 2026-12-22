# Gardenia | A pointwise range for the logarithmic height estimate

## The result for candidates

Assume `FiveNoFive.Data n S` and `CamelliaFree n S d` as in [Camellia](../camellia/README.md). This is the restricted five-prime support case of Erdős 1052. In particular, e = v₂(n), d > 1 divides 2ᵉ + 1, 3 ∤ d and the associated forest has zero odd cost.

Write j = ⌊log₂ d⌋ + 1, D = 2ʲ − d, s = ⌊log₂ e⌋ and u = |e − 2j|. The height h = `bayHeight d` is the least odd integer at least j − ⌊log₂ D⌋. Put g = e + 4 − 4h.

[**gardenia_range**](GardeniaRange.lean) proves **4h + s ≤ e + 15 for every such candidate with e < 65,536**. No exceptional set is needed. [**gardenia_data**](GardeniaData.lean) gives the following simultaneous restrictions on every possible failure.

- e ≥ 65,536 and 104u < e.
- u² < (2e − u)g, where 3 ≤ g ≤ s − 12 and g is never 2 modulo 3.
- If e < 2j then u ≤ g + 2.
- If e < 524,288 then e = 4h − 1.
- Whenever e = 4h − 1, necessarily 2j < e, h ≡ 5 modulo 12 and both 2·2ʰ − 3 and 4·2ʰ − 7 are prime.

[**gardenia_bound**](GardeniaData.lean) gives u² + (2e − u)·4h < (2e − u)(e + 4) for every candidate with 2j ≤ e, even if the logarithmic estimate holds. This improves the earlier constant 6 on that side. On the opposite side, the improvement is proved for paths with one leaf, including all possible failures. No claim is made here for arbitrary upper forests with several leaves.

The logarithmic estimate remains open in general. [Edelweiss](../edelweiss/README.md) supplies complementary estimates outside exceptional sets. The original cost bound, Birch alternative and Erdős 1052 remain unresolved.

## A separate divisor inequality

[**gardenia_divisor**](GardeniaDivisor.lean) applies when d > 1 divides 2^(a+c) + 1, a < c, a+c is odd, and d−1 is obtained from zero by appending a zero or a block of four ones in binary. For any nonnegative integer H,

    2^H |d − 2^a| ≤ 2^a    implies    2H(3a + c) < a(a + 3c).

Here the vertical bars denote absolute value. The equivalent width statement [gardenia_ivy](GardeniaIvy.lean) has u = c − a, e = a + c and u² < (2e − u)(e − 4H). The proof needs neither a forest nor primality of d.

## Proof outline

1. With 2j < e, B = 2ᵘ and dq = BD² + 1, [Fern](../fern/README.md) gives q² > 4B under the digit condition. For D < 2^(j−h+1) and g < u, take b = j−h+1 and k = j+u+2−2h. Then q < 2ᵏ by the integer slack estimate and oddness. The case u ≤ g follows directly. See [GardeniaInitial](GardeniaInitial.lean) and [GardeniaLower](GardeniaLower.lean).
2. Start the signed recurrence at (X,Y) = (D,−1). A step 2ʷZ = qX − Y, w ≤ u, preserves positivity of the first coordinate and the inequalities Y ≥ −1 and 2Y ≤ qX under (X,Y) ↦ (Z,X). In particular 2ʷZ ≤ (q+1)X ≤ 2ᵏX. [GardeniaRun](GardeniaRun.lean) also retains the reverse congruence of [Thyme](../thyme/README.md).
3. Write j = nu + w with 0 ≤ w < u. The terminal exponents A = b + nk − nu and C = b + (n+1)k − nu − w satisfy min(w,u−w) < A+C = (n+1)g. The identities 4A+u = 2w+(2n+1)g and 4C+2w = u+(2n+3)g allow [GardeniaRegion](GardeniaRegion.lean) to remove the previous loss in each range of w. The exceptional negative unit is impossible by positivity. [GardeniaWidth](GardeniaWidth.lean) combines these bounds.
4. Multiple leaves on the lower side force j ≥ 2h+2. On a single upper path, the reverse quotient estimate gives 2ᵘ < 2q, hence u ≤ g+2. See [GardeniaForest](GardeniaForest.lean). [Fern](../fern/FernForest.lean) gives g ≥ 3. Failure forces g ≤ s−12 and s ≥ 15. As h is prime and e ≡ 1 modulo 6, the value g ≡ 2 modulo 3 is impossible. Thus g = 3 throughout s ≤ 18 on failure.
5. When g = 3 and h ≥ 7 the only possible upper gaps are 1, 3 and 5. [GardeniaEdge](GardeniaEdge.lean) eliminates these by the sharpened quotient bound and congruences modulo 3 and 8. On the lower side, 4D ≥ 7·2^(j−h) by [FernEdge](../fern/FernEdge.lean). [GardeniaParent](GardeniaParent.lean) uses uniqueness of the exponent in a prefix d+L = 2ᵃp with 0 ≤ L < 2ᵃ. Applying it twice forces the next two parent labels above 2ʰ−1. Their primality implies h ≡ 1 modulo 4, since h ≡ 3 would make the second parent a multiple of 5.
6. In the first remaining range s = 15, h lies between 8193 and 16384 and is 5 modulo 12. For every one of these 682 values, [GardeniaTable](GardeniaTable.lean) checks either 5 ∣ 4h−1, forbidden by the Data hypotheses, or a proper divisor of one of h, 2ʰ−1, 2·2ʰ−3 and 4·2ʰ−7. [GardeniaSieve](GardeniaSieve.lean) and [GardeniaEquality](GardeniaEquality.lean) connect these exact integer checks to the candidate.
7. Thus e ≥ 65,536. If e ≤ 104u then u² < (2e−u)g ≤ 207ug implies e < 21,528g. This contradicts 21,528·3 ≤ 65,536 when s ≤ 18 and 21,528(s−12) ≤ 2ˢ for s ≥ 19. See [GardeniaTight](GardeniaTight.lean).

## Verification

The 25 Lean modules report 41 theorems. The table uses `decide +kernel`. Its 35-bit rows contain a 32-bit divisor and a three-bit selector. [trial.py](trial.py) reproduces the table and [trial.csv](trial.csv) for inspection. Run a copy of the script in a scratch folder with Python 3. The Lean proof uses the literal table and has no Python dependency for the arithmetic.

For the complete archive, use Lean 4.33.1, built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space and run `bash ember-next/gardenia/verify-all.sh` from the extracted directory. This checks manifests and compares rebuilt axiom reports byte for byte. To use the original upstream objects, add them to `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`. See [Camellia](../camellia/README.md) for the portable base and scope.
