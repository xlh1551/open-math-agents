# Endive | Upper-side restrictions at all exponents

Assume `FiveNoFive.Data n S` and `CamelliaFree n S d`. Write e = v₂(n), s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d. An **upper failure** means e < 2j and 4h+s > e+15.

[EndiveWidth](EndiveWidth.lean) proves that every upper failure satisfies 4h+2j ≤ 2e, without an upper bound on e. More precisely the difference 2e−4h−2j must obey the following constraints.

| e modulo 4 | Possible difference |
|---|---|
| 1 | 10, 12 or at least 14 |
| 3 | 0, 8 or at least 14 |

If e is a prime square, [EndiveSquare](EndiveSquare.lean) proves **8h+s+24 ≤ 2e** for upper failures. [Nerine](../nerine/NerineData.lean) gives the constant 14 for all upper prime squares. The new estimate assumes failure. It does not settle the general logarithmic inequality, cost bound or Erdős 1052.

## Matching the two ends of d

Set u = 2j−e, g = e+4−4h, 2m = u+g, T = m+1−u. [Dill](../dill/DillData.lean) gives g ≥ 27. Gardenia gives u ≤ g+2 so T ≥ 0. When T ≥ 10 we immediately have g−u ≥ 18. This leaves T = 0 through 9. [EndiveData](EndiveData.lean) retains the cofactor f, with df = 2ᵉ+1 and x = e−j. The integer q satisfies d + 2ᵘ f = 2ʲ⁺¹ + q.

Put D = 2ʲ−d, a = j−h, P = ⌊D/2^(a−8)⌋ and n₀ = ⌊(q−1)/2^(m−8)⌋. The band inequalities from Lantana give

    q−1 < 2^(m−2) (D/2ᵃ)² < q.

Thus 256 ≤ P < 512, P² < 1024(n₀+1), and 1024n₀ < (P+1)². [EndiveBand](EndiveBand.lean) proves these comparisons by integer multiplication.

All quotients ⌊(d−1)/2ⁱ⌋ have residue 0, 1, 3 or 7 modulo 15 by the Ivy condition. [EndiveHigh](EndiveHigh.lean) applies this near a. At a it forces h ≡ 1 modulo 4, and at a−i for i up to 8 it restricts P. [EndiveLow](EndiveLow.lean) applies the same test at u−c for 0 ≤ c ≤ 9−T using the cofactor equation. The powers reduce modulo 15 since x+1 ≡ T and e ≡ w modulo 4.

Let Y = ⌊(d−1)/2ᵘ⌋ and N = ⌊n₀/2^(9−T)⌋. We have Y+f = 2^(x+1)+N. In particular Y+1 ≡ N modulo 8, and Y ≡ N+2ᵀ−2ʷ−1 modulo 15. Four successive quotient residues of Y restrict those two remainders. [EndiveLift](EndiveLift.lean) and [EndiveSuffix](EndiveSuffix.lean) check 15 additional low digits by recovering f modulo 32768 from d and checking Y modulo 15·32768. The inversion is verified by multiplication.

Of 256 choices for P, 19 pass the top test, giving 29 pairs (P,n₀) before the bottom test. The numbers of distinct triples (w,T,n₀) after the bottom, mod 8 and 15-bit tests are 32, 12 and 7. [EndiveCases](EndiveCases.lean) proves the following necessary conditions for T ≤ 9.

| w | T | n₀ |
|---:|---:|---|
| 3 | 3 | 64 or 71 |
| 3 | 7 | 64 |
| 1 | 8 | 64 |
| 1 | 9 | 64, 241 or 248 |

These are candidate rows. No existence claim follows from passing the tests.

## Prime squares

For e = p² the residue w is 1. If T ≥ 10, Nerine gives s+14 ≤ u+g. At T = 8 or 9 and n₀ = 64, the bound q ≤ 65·2^(m−8) strengthens Nerine's estimate to s+18 ≤ 2m. In the other two cases [EndiveSixteen](EndiveSixteen.lean) forces q ≡ 1 modulo 16. Indeed d ≡ 9 modulo 16 would give d ≡ 25 and f ≡ 9 modulo 32, contradicting the quotient residue of ⌊Y/32⌋. [EndiveGain](EndiveGain.lean) then gives s+16 ≤ 2m. Combining each estimate with g−u = 2T−2 gives s+32 ≤ 2g, as required.

## Reproduction

[check.py](check.py) recomputes the finite tests with ordinary integer arithmetic and a modular inverse. The 14 Lean modules and 25 theorem reports use only propext, Classical.choice and Quot.sound, with finite reductions checked in the kernel. The two replays start with empty Endive directories against prebuilt portable and original dependencies. For the entire portable chain run `bash ember-next/endive/verify-all.sh` from the extracted complete archive root with Lean 4.33.1, scratch TMPDIR and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on LEAN_PATH. The original route uses CAMELLIA_FULL_UPSTREAM=1 and the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.
