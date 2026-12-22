# Dill | A width restriction on failures below 2³⁹

[DillEndpoint](DillEndpoint.lean) proves the following under `FiveNoFive.Data n S` and `CamelliaFree n S d`. Write e = v₂(n), j = bayWidth d (the bit length of d), h = bayHeight d, u = |e−2j| and g = e+4−4h.

    e < 2³⁹  and  e ≤ 2j+28   imply   4h + ⌊log₂ e⌋ ≤ e+15.

This includes every e < 2j and both prime and composite exponents within that range. With no upper limit on e, [dill_gap](DillData.lean) shows that a failure requires g ≥ 27 or e ≥ 2j+29. [Cassia](../cassia/README.md) still gives the all-width result for e < 524288. At larger e, the cases further below the midpoint in width remain open, as do the unrestricted inequality, cost estimate and Erdős 1052.

## Proof

Assume a failure. [Gardenia](../gardenia/GardeniaData.lean) supplies 3 ≤ g ≤ ⌊log₂ e⌋−12, 104u < e, e ≥ 65536, and u ≤ g+2 if e < 2j. The exponent is odd. To disprove a failure with g < 27 and e < 2j+29 it therefore suffices to check g ≤ 25, u odd between 1 and 27. There is ample room for 311 binary digits of d.

[DillData](DillData.lean) keeps the quadratic congruence from [Kalmia](../kalmia/KalmiaSide.lean) together with the size and parity information from [Poppy](../poppy/PoppyBuild.lean). For 2m = u+g there is an odd q ≤ 2ᵐ, hence q < 2ᵐ ≤ 2ʷ where w = (u+25)/2. We have

    A d² + C ≡ d q  (mod 2ʲ)
    (A,C) = (1,2ᵘ) if e < 2j,   (2ᵘ,1) if e > 2j.

[DillOdd](DillOdd.lean) rules out q = A+C. This equality would imply (Ad−C)d ≡ Ad−C. The factor Ad−C is positive and odd, so d ≡ 1, contradicting 1 < d < 2ʲ.

The remaining evidence is a finite binary search checked by the kernel. We have d ≡ 1 modulo 8 and Ivy(d−1), meaning all runs of ones in d−1 have length divisible by four. [Yucca](../yucca/YuccaWord.lean) allows a decomposition d = a + b z with a = 1, b = 8 and Ivy(z). Each step consumes either one zero or four ones, sending (a,b) to (a,2b) or (a+15b,16b).

1. [DillWord](DillWord.lean) enumerates these choices until 2ʷ divides b. We then know d modulo 2ʷ.
2. [DillTrial](DillTrial.lean) tests a proposed residue for q by multiplication. Odd d is cancellable and q < 2ʷ, so the residue identifies q exactly. The proof requires no assumption about the inverse algorithm.
3. [DillTail](DillTail.lean) eliminates q by finding a mismatch modulo b or checking both children with the same q. Exhausting the recursion budget without a mismatch fails the check. The invariant b·2^(4r) ∣ 2ʲ for r remaining steps guarantees every test uses a valid modulus.

[DillTable](DillTable.lean) combines all 14 distances and both sides, using [DillCheck](DillCheck.lean), [DillRows](DillRows.lean) and [DillLast](DillLast.lean). For e < 2³⁹, Gardenia gives g ≤ 26 and [dill_gap](DillData.lean) finishes the argument.

## Reproduction

The independent [check.py](check.py) uses Python's modular inverse and an explicit stack. It confirms the following counts. Depth starts at one for the first test at a leaf.

| Side | Prefixes | q = A+C | Tail calls | Maximum depth | Largest modulus |
|---|---:|---:|---:|---:|---:|
| e < 2j | 8562 | 12 | 46816 | 54 | 2⁹² |
| e > 2j | 8562 | 12 | 31106 | 21 | 2⁶⁵ |

The Lean proof uses no Python result. The audit covers 10 modules and 28 theorem reports, allowing only propext, Classical.choice and Quot.sound. Both replays start with empty Dill build directories and separate prebuilt portable and original dependencies. To build the whole portable chain from the extracted complete archive, set TMPDIR to scratch, use Lean 4.33.1 and put built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on LEAN_PATH. Run `bash ember-next/dill/verify-all.sh`. For the original route set CAMELLIA_FULL_UPSTREAM=1 and include the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.
