# Jade | A logarithmic range for prime exponents

Assume `FiveNoFive.Data n S`, `CamelliaFree n S d` and a **prime** exponent e = v₂(n). Write j = ⌊log₂ d⌋ + 1, h = bayHeight d and s = ⌊log₂ e⌋ as in [Iris](../iris/README.md). [jade_range](JadePrime.lean) proves **4h + s ≤ e + 15** whenever

- e ≤ 2j + s + 2, or
- e is not 3 modulo 8 and e ≤ 2j + s + 3, or
- e is 1 modulo 8 and e ≤ 2j + s + 6.

There is no exceptional set in these statements. The conclusion is conditional on the above candidate assumptions. The full logarithmic estimate, the cost problem and Erdős 1052 are still open.

## Quantitative bounds

Let u = e − 2j and B = 2ᵘ. [jade_prime](JadePrime.lean) shows that failure requires e > 2j and the following bounds.

| e modulo 8 | Necessary size of B | Consequence for u |
| --- | --- | --- |
| 1 | B > 90e | u ≥ s + 7 |
| 3 | 17B ≥ 96e | u ≥ s + 3 |
| 5 | B > 10e | u ≥ s + 4 |
| 7 | B > 14e | u ≥ s + 4 |

If e + 1 ≠ 4h then B > 6e in all four cases. These lower bounds complement the upper bounds in Iris. Together they restrict the possible distance of j from e/2.

## Proof

1. By [Peony](../peony/PeonySingle.lean), failure with e prime implies 2j < e. There is a positive integer q with dq = B(2ʲ − d)² + 1, 2q ≤ B and e ≤ 4B + q + 4. From [Camellia](../camellia/CamelliaResidue.lean) we have 120e ∣ d−1. By [Gardenia](../gardenia/GardeniaData.lean), e ≥ 65,536. It follows that u ≥ 13. Thus V = 2^((u+3)/2) satisfies 32V ≤ B, 8 divides B and V, and q ≡ 1 modulo 8.
2. [JadeSign](JadeSign.lean) expands the identity to d(2^⌊e/2⌋ V + q) = 1 + 2ᵉ + Bd². Euler's criterion and the supplementary law for 2 give 2^⌊e/2⌋ ≡ χ modulo e, with χ = 1 for e ≡ 1,7 modulo 8 and −1 otherwise. Consequently **ke = 3 + B − q − χV** for a positive integer k.
3. Since ke ≡ 2 modulo 8, k ≡ 2 or 6 modulo 8 according as e is 1 or 3 modulo 4. The same identity modulo smaller divisors of d−1 restricts k further. At e ≡ 1 modulo 8 the sign agrees modulo 15, forcing 15 ∣ k. At e ≡ 5 it agrees modulo 5, forcing 5 ∣ k. At e ≡ 3 it agrees modulo 3. At e ≡ 7 the opposite sign modulo 3 forces 3 ∤ k. [JadePlus](JadePlus.lean) and [JadeMinus](JadeMinus.lean) give k ≥ 90, 6, 10, 14 respectively in residue order 1, 3, 5, 7.
4. For χ = 1 we have ke < B. For χ = −1, 16ke ≤ 17B. In addition, [JadeScale](JadeScale.lean) shows that g = e + 4 − 4h ≥ 9 implies q > 2V, hence ke < B. The height h is odd, so g ≡ e modulo 8. We know g ≥ 3 and g is never 2 modulo 3. Thus the negative sign permits g < 9 only when g = 3. [JadeBound](JadeBound.lean) and [JadePrime](JadePrime.lean) combine the estimates.

## Verification

Eight new Lean modules contain 20 checked theorem reports. The complete archive includes the prior proofs through [Iris](../iris/README.md). With Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`, set `TMPDIR` to scratch space and run `bash ember-next/jade/verify-all.sh`. Set `CAMELLIA_FULL_UPSTREAM=1` with the original upstream objects available to replay with those inputs. See the Camellia notes for the scope of the portable base.
