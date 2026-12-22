# The complementary width range

Use the local forest in ../nettle/README.md. Here a denotes its width, d its root product, h the cost of its least node, and L the sum of v−1 over all leaves of cost v. Assume d divides 2^e+1.

## Statements

* **Multiple leaves** (`peony_multiple` in PeonyMultiple.lean). If 2a ≤ e and at least two leaves occur, then L+3h < e+7 and 5h < e+7. The midpoint is included and the index can be composite.
* **Prime index** (`peony_alternative` in PeonyHeight.lean). Put s = floor(log₂ e). For every prime e,

      36h + 2s < 9e + 120

  unless the forest is a single path with 3e < 8a and 2a < e. In this remaining range set u = e−2a, B = 2^u, D = 2^a−d and q = (BD²+1)/d. An exception must also satisfy 2q ≤ B and e ≤ 4B+q+4. These are necessary conditions only. The theorem leaves this range open.
* The narrower conclusion `peony_log` assumes 8a ≤ 3e and has no exception. For 2a > e the stronger `oleander_height` in the preceding stage gives 4h+s ≤ e+14 for every prime index. All statements concern nonempty forests.

## Proof guide

For 2a ≤ e, divisibility by d makes q integral and the Nettle interval estimates give q·2^(2h) < 2^(a+u+6).

1. PeonyLeaves marks every leaf at cost one and obtains a signed representative Z of d modulo 2^h with |Z| < 2^b, where b = a−L. With two leaves or more, L ≥ 2h and b ≥ 2, so q ≥ B·2^b ≥ 4B. The polynomial BZ²+1−qZ vanishes modulo 2^h. It cannot vanish as an integer since that would give Z = 1 and q = B+1. Its absolute value is less than 2q·2^b. This gives L+3h < e+7.
2. For a single path with odd prime index, e > 4B+q+4 would force q = 3+B ± 2^((u+3)/2) by the sign argument of Oleander with the factors exchanged. Then d ≡ 3 modulo 8. The root relation d+1 = 2^v x with x odd and d,x ≡ 1 modulo 3 forbids v = 2, a contradiction. If B < 2q one now has e ≤ 9q, enough for 4h+s ≤ e+15.
3. PeonyPowers and Third use d dividing 2^(e−t)D^k + 2^(ka−t) with t = min(e,ka) for k = 3 and 4. For e ≥ 3a this gives 13h < 3e+40.
4. For 2a < e ≤ 3a, h ≥ 4, set R = (D³+2^(3a−e))/d. Then R·2^(3h) < 2^(2a+8). Modulo the prime e put X = 2^a, U = R+1 and V = 2R−1. Since d ≡ 1 and 2^e ≡ 2, one has 3X³+6X = 6X²+2U. Two squarings yield 81Z³+144V²Z = 216VZ²+16U⁴ with Z = X⁴.
5. If 8a ≤ 3e, choose nonnegative w,t with t ≤ 1 and 2w+8a = 3(e−1)+2t. Fermat gives 2^w Z = ±2^t modulo e. After scaling the cubic, the two positive integer sides of the resulting signed congruence differ modulo 2 or 16. Their sum therefore bounds e and is less than 2^12·2^(3w)·R⁴. PeonyGain combines these estimates. PeonyHeight assembles the prime-index alternative.

This archive proves local estimates independent of a Birch exclusion. The original cost question and the application to arbitrary candidates remain open.

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH, the built Mathlib and its packages on LEAN_PATH, and select scratch space with TMPDIR. From the root of the combined archive run

```bash
bash ember-next/peony/verify-all.sh
```

The script checks each required manifest, compiles in a fresh directory and compares every axiom report with the archived copy. The permitted axioms are propext, Classical.choice and Quot.sound. The local audit.py also checks declaration coverage and rejects placeholders.
