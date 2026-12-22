# Yucca | Pointwise exclusions near twice the width

Assume [FiveNoFive.Data n S and CamelliaFree n S d](../camellia/README.md). Put e = v₂(n), j = bayWidth d, h = bayHeight d, G = e+4−4h, s = ⌊log₂ e⌋ and u = max(e−2j,0).

Lean verifies **4h+s ≤ e+15** throughout the following ranges.

| Additional assumption | Range |
|---|---|
| e is prime | e ≤ 2j+38 |
| 4h = e+1 | e ≤ 2j+52 |
| e < 524288 | e ≤ 2j+52 |

The last two rows allow composite exponents. Equivalently a failure in the first row requires 2j+39 ≤ e. In either of the last two it requires 2j+53 ≤ e. These conclusions are pointwise. They complement the variable bounds in [Jade](../jade/README.md) and [Xenon](../xenon/README.md), which remain stronger for some larger exponents.

[YuccaGeneral](YuccaGeneral.lean) · [YuccaEndpoint](YuccaEndpoint.lean) · [YuccaComposite](YuccaComposite.lean)

A further restriction for **any** failure, including composite e, is u < G+16 whenever u ≤ 37. More generally if G < u and w ≤ u, any successfully certified row `yuccaCheck u w` implies 2w < u+G. There is no claim of a solution to the unrestricted logarithmic estimate, cost problem or Erdős 1052.

## Why a finite search suffices here

On the lower side 2j < e, [PeonyLower](../peony/PeonyLower.lean) gives a natural quotient q satisfying

    d q = 1 + B(2^j−d)²,     B = 2^u.

Every failure under consideration has 2u ≤ j by Gardenia. Consequently dq ≡ 1+B d² modulo B². Camellia gives d ≡ 1 modulo 8, and d−1 obeys the [Ivy rule](../ivy/IvyGrammar.lean). Starting at zero it can be built by z ↦ 2z and z ↦ 16z+15. [Fern](../fern/FernDecode.lean) implies q² > 4B.

We need a bound q < 2^w with 3 ≤ w ≤ u.

* For prime e, the [Xenon witness](../xenon/XenonWitness.lean) and Jade give u ≥ s+3, while G ≤ s−12. Both G and u are odd, so u−G ≥ 16. The [Gardenia bound](../gardenia/GardeniaInitial.lean) gives q < 2^((u+G)/2) ≤ 2^(u−8).
* For G = 3, [Iris](../iris/IrisEdge.lean) gives 2j < e and 4q² ≤ 25B. With Fern's stronger lower bound 2401B < 512q² this excludes u = 1. Hence w = (u+3)/2 works. For e < 524288 every failure has G = 3 by [IrisCandidate](../iris/IrisCandidate.lean).

See [YuccaCaps](YuccaCaps.lean), [YuccaPrimeCase](YuccaPrimeCase.lean) and [YuccaEdgeCase](YuccaEdgeCase.lean).

## The search and its proof

1. Strip the three trailing zeros from d−1. Starting at a = 1, b = 8 and n = w−3, write d = a+bz with z obeying Ivy. Each step consumes one zero or four ones at the low end of z. The search visits both possibilities. At a leaf, d ≡ a modulo 2^w. [YuccaWord](YuccaWord.lean) proves coverage, including a run of ones that crosses the cutoff.
2. Since w ≤ u, we have aq ≡ 1 modulo 2^w. [YuccaCheck](YuccaCheck.lean) computes a candidate q by a finite geometric sum and checks the product. [YuccaInverse](YuccaInverse.lean) uses uniqueness below 2^w. Discard q if q² ≤ 4B.
3. Compute a candidate x below B² and check that x is odd and xq ≡ 1+B x² modulo B². The exact formula producing x is immaterial to the proof. First cancel the odd q modulo B to get x ≡ d modulo B. Then Bx² ≡ Bd² modulo B². Cancelling q again yields x ≡ d modulo B². [YuccaLift](YuccaLift.lean) proves this implication.
4. The low 2u bits of x−1 must satisfy the Ivy rule, with the last three bits unrestricted. Every surviving branch fails this check. [YuccaTrial](YuccaTrial.lean) and [YuccaSound](YuccaSound.lean) prove that a successful Boolean check excludes every corresponding witness. If a candidate product is incorrect the check itself fails.

The certified rows use odd u from 3 through 37 at w = max((u+3)/2,u−8), and odd u from 39 through 51 at w = (u+3)/2. A bound at a smaller w is also covered by a successful larger width at the same u. [YuccaTable](YuccaTable.lean) combines [First](YuccaFirst.lean), [Middle](YuccaMiddle.lean), [High](YuccaHigh.lean) and [Band](YuccaBand.lean). The largest rows are split into subtrees with at most 1252 leaves each to fit the memory limit. All finite proofs use Lean kernel reduction.

## Verification

Eighteen new Lean modules have 72 audited theorem reports. Two clean replays use separate empty directories with portable and original prebuilt dependencies. [check.py](check.py) reconstructs the 25 rows by ordinary modular inversion and counts 23923 prefix branches. Before the lower bound only (u,q) = (3,1) and (11,17) remain. An additional test enumerates 88060 odd q over the first twelve rows and solves for d one bit at a time. Both checks agree.

For a full replay use Lean 4.33.1 with built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch and run `bash ember-next/yucca/verify-all.sh` from the complete archive root. The optional original route needs `CAMELLIA_FULL_UPSTREAM=1` and original dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport. The [audit](audit.py) allows only propext, Classical.choice and Quot.sound.

## Separate density argument

[DENSITY.md](DENSITY.md) gives a paper proof aimed at measuring the exceptional set relative to all primes. Its second moment and density conclusion await Lean verification. [density_check.py](density_check.py) independently checks arithmetic identities and estimates in small examples. Neither the note nor these numerical examples are premises of the Lean certificates above.
