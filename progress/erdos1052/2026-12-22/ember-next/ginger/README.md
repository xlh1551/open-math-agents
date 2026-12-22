# Ginger | Recovering a candidate divisor at a prime exponent

Assume `FiveNoFive.Data n S`, `CamelliaFree n S d`, and that e = v₂(n) is prime. Write s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d and g = e+4−4h. A failure means 4h+s > e+15. Earlier work forces 2j < e and u = e−2j ≥ max(39,s+3) in that case.

## New pointwise restrictions

For any nonnegative integer a, an exponent satisfying one of the following conditions can fail only in the displayed range.

| Hypothesis | Necessary lower bound |
|---|---|
| `16384 · abs(e−2^a) ≤ e` | u ≥ s+14 |
| e ≡ 1 modulo 8 and `4194304 · abs(e−2^a) ≤ e` | u ≥ s+24 |

The proofs are [ginger_range](GingerPrime.lean) and [ginger_range_one](GingerResidue.lean). Both endpoints are included. The general height inequality, cost estimate and Erdős 1052 remain open.

## Recovery

[Quill](../quill/README.md) already proves that there is at most one exceptional d at each e. Ginger gives an explicit computation from e and a trial width j. This computation is conditional on a failure. An output by itself is insufficient to exhibit one.

[ginger_prime](GingerPrime.lean) recovers q and h whenever u+g ≤ 2s+12, including u ≤ s+24 since g ≤ s−12. Put 2m = u+g, B = 2ᵘ and V = 2^((u+3)/2). [Xenon](../xenon/XenonWitness.lean) gives

    q + ek = B+3−V   for e ≡ 1 or 7 modulo 8,
    q + ek = B+3+V   for e ≡ 3 or 5 modulo 8,

and k modulo 120 is the computable `xenonK e u`. Because q < 2ᵐ ≤ 64·2ˢ < 120e, subtracting e times this residue and reducing modulo 120e gives q exactly. [GingerData](GingerData.lean) proves 2^(m−2) < q < 2ᵐ. Consequently m is either ⌊log₂ q⌋+1 or ⌊log₂ q⌋+2. The residue 2m−u ≡ e modulo 8 selects exactly one, since h is odd. Now 4h = e+4+u−2m.

[ginger_digits](GingerPrime.lean) proves that when u ≤ s+24, `gingerLift u (gingerQ e u) i` equals d modulo 2ⁱ at every i ≤ j and equals d itself at j. [GingerLift](GingerLift.lean) begins at zero and sets the next bit by testing

    2ᵘ d² + 1 ≡ d q   modulo 2^(i+1).

Adding 2ⁱ leaves the left side unchanged modulo 2^(i+1) and changes the right side since q is odd. Every resulting prefix of d−1 must satisfy the Yucca binary test, so failure of any prefix test rules out the trial width.

## Near a power of two

Suppose u ≤ s+13. [GingerNear](GingerNear.lean) proves that 2ᵘ cannot lie within e/2 of eb for any b divisible by four. Indeed q < e and 4V ≤ e force |k−b| < 2, while ek ≡ 2 modulo 8 and e is odd. For the first interval take b = 2^(u−a). Then s ≤ a ≤ s+1, so 4 divides b and b ≤ 8192.

For the second interval k ≡ 90 modulo 120. Every power of two b satisfies k+38 ≤ b or b+26 ≤ k. If u ≤ s+23, then |2ᵘ−eb| ≤ 2e, q < 32e and V ≤ 4e. Both alternatives contradict the signed equation.

## Verification

The 6 modules and 16 theorem reports are audited for propext, Classical.choice and Quot.sound. [check.py](check.py) exercises 1614 signed residue examples and 288 exhaustive small lifting tests. The Lean proof is independent of these tests.

The two clean replays use separate prebuilt portable and original dependencies. For the portable chain, use Lean 4.33.1 with built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on LEAN_PATH. Set TMPDIR to scratch and run `bash ember-next/ginger/verify-all.sh` from the extracted complete archive root. For the original route set CAMELLIA_FULL_UPSTREAM=1 and provide the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.
