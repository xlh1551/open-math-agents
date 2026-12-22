# Fennel | Prime-square exponents below 2⁸⁵ on the upper side

[FennelSquare](FennelSquare.lean) proves that, under `FiveNoFive.Data n S` and `CamelliaFree n S d`, with e = v₂(n), j = bayWidth d and h = bayHeight d,

    e = p² for prime p,   e < 2j,   e < 2⁸⁵    imply    4h + ⌊log₂ e⌋ ≤ e+15.

This raises [Nerine's](../nerine/NerineFailure.lean) cutoff of 2⁶¹ for this case by a factor of 2²⁴. The [all-width result](../cassia/README.md) remains e < 524288. The general pointwise inequality, the cost estimate and Erdős 1052 are open.

## Which cases matter

Write s = ⌊log₂ e⌋, g = e+4−4h and u = 2j−e. If the target fails with e < 2j and e a prime square, Nerine forces g ≥ 49 and u ≥ 27. Also g ≡ 1 modulo 8 because h is odd and e is an odd square. [Gardenia](../gardenia/GardeniaData.lean) gives g ≤ s−12 and g ≢ 2 modulo 3. In particular 65 is impossible. It therefore suffices to eliminate 49 and 57 to obtain g ≥ 73 and s ≥ 85.

[FennelExclude](FennelExclude.lean) eliminates both values assuming only [EndiveRecord](../endive/EndiveData.lean) and u ≥ 27. In particular the finite exclusions apply to any upper failure with that distance, independent of primality of the square root.

## Leading digits

Use [Endive's](../endive/README.md) notation, with 2m = u+g and T = m+1−u. Either value of g forces e ≡ 1 modulo 4. By Endive, T ≥ 8. Since u = g+2−2T and u ≥ 27, T ≤ 12 at g = 49 and T ≤ 16 at g = 57.

This time retain 16 fractional bits of (2ʲ−d)/2^(j−h), giving the integer P. Put w = m−16, n₀ = ⌊(q−1)/2ʷ⌋, v = 17−T and N = ⌊n₀/2ᵛ⌋. Now w+v = u. [FennelBand](FennelBand.lean) gives

    P² < 262144(n₀+1),     262144n₀ < (P+1)².

[FennelCheck](FennelCheck.lean) first tests the leading eight fractional bits and then extends the surviving prefixes by eight more bits. [FennelHigh](FennelHigh.lean) and [FennelLow](FennelLow.lean) justify the modular tests. Of the 250 possible high prefixes, 428 pairs (P,n₀) pass the rounding tests. The bottom prefix tests leave 179 distinct pairs (T,n₀), reduced to 51 by the mod 8 test. Nine apply at both gaps and the remaining 42 apply at 57 only.

## Checking each allowed pair

At a prefix d = a+bz with b = 2ⁱ, [FennelCut](FennelCut.lean) uses the cofactor f, x = e−j and Y = ⌊(d−1)/2ᵘ⌋. Since df ≡ 1 modulo b, we can recover f modulo b by a checked inverse. Then Y+f = 2^(x+1)+N gives y = Y mod b. We also know Y ≡ N+2ᵀ−3 modulo 15. The quotient ⌊Y/b⌋ has residue 0, 1, 3 or 7 modulo 15 by Ivy. Consequently some k in this list must satisfy y+bk ≡ N+2ᵀ−3 modulo 15. The search discards a prefix only if all four options fail after verifying the inverse.

The remaining paths split by one zero or four ones as in [Dill](../dill/README.md). At 2ʷ ∣ b, we know q ≡ d modulo 2ʷ from the cofactor equation. Odd q rules out a zero remainder, so [FennelQuotient](FennelQuotient.lean) determines q = n₀·2ʷ + (a mod 2ʷ). [FennelRun](FennelRun.lean) invokes Dill's verified continuation test on d²+2ᵘ ≡ dq modulo 2ʲ. The budget of 72 steps covers every branch. Each test uses at most 37+4·72 = 325 digits, and j ≥ 325.

| g | Rows | Prefixes visited | Leaves | Continuation tests | Maximum depth |
|---|---:|---:|---:|---:|---:|
| 49 | 9 | 1703 | 308 | 4108 | 41 |
| 57 | 51 | 12389 | 2277 | 35559 | 66 |

## Verification

[check.py](check.py) uses the independent prefix arithmetic in [Endive](../endive/check.py) and a stack search with Python modular inverses. Lean checks the finite tests by kernel reduction. The 13 modules contain 42 theorem reports. The audit allows propext, Classical.choice and Quot.sound.

The original-dependency run exceeded Lean’s memory budget when the high table was one kernel reduction. The final version checks 16 blocks of 16 first prefixes and a separate group for each of the nine offsets at gap 57. Each of the 256 first prefixes is covered by its quotient and remainder modulo 16.

The two clean Fennel replays use separate prebuilt portable and original dependencies. To rebuild the portable chain from the complete archive use Lean 4.33.1, built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and dependencies on LEAN_PATH, and a scratch TMPDIR. Run `bash ember-next/fennel/verify-all.sh` from the extracted archive root. For the original route set CAMELLIA_FULL_UPSTREAM=1 and supply the original project dependencies including FiveNoFiveIndexShapes and FiveNoFiveSmallIndexSupport.
