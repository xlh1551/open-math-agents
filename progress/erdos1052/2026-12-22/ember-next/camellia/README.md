# Camellia | Concrete divisors with zero odd cost

The Lean results here start from the project's actual `FiveNoFive.Data n S`. This is the restricted five-prime support case of Erdős 1052. It includes unitary perfection, the support and residue hypotheses, and the witness condition. Write e = v₂(n), the exponent of 2 in n. Let

- d > 1 divide 2ᵉ + 1, with 3 ∤ d,
- U = `forest (ordinary n S) d`, the labels reachable from the ordinary prime divisors of d,
- `oddCost S U = 0`, so the product of p+1 over U has zero valuation at every prime in S.

These are the additional hypotheses `CamelliaFree n S d` in [CamelliaBalance](CamelliaBalance.lean). They are exactly the conditions of CedarFree after expanding elmTree. Set N = |U|, j = ⌊log₂ d⌋+1, h = the least odd integer at least j−⌊log₂(2ʲ−d)⌋, s = ⌊log₂ e⌋ and u = |e−2j|. The numerical decoders are `bayWidth` and `bayHeight`.

## What Lean proves

The target is **4h + s ≤ e + 15**. All the following conditions on failure hold simultaneously.

| Hypothesis on e | Necessary conditions if the target fails | Proof |
|---|---|---|
| Only Data | d is prime, d ∈ U, e ≥ 2048, 32u < e, 4e < 9N² and the order of −2 modulo d is e | [camellia_candidate](CamelliaCandidate.lean) |
| Only Data | 120e divides d−1, and d satisfies WattlePath | [camellia_residue](CamelliaResidue.lean) |
| Prime | 2j < e, e < 32s(j−h+2−N)², and each p ∈ U other than 2ʰ−1 satisfies 20v₂(p+1) ≤ e+14(e−2j)+s+4 | [camellia_prime](CamelliaPrime.lean) |

Even without a failure hypothesis, [camellia_bound](CamelliaCandidate.lean) proves u² + (2e−u)·4h < (2e−u)(e+6), and [camellia_leaf](CamelliaDecode.lean) proves both h and 2ʰ−1 prime.

The [uniform theorem](CamelliaPrime.lean) applies for M ≥ 32 and prime e in (100M, 200M]. It supplies one set E of integer exponents, independent of n, S and d, with |E| ≤ 1024 M^(75/76). Outside E, the target holds if e ≤ 2j + 4⌊log₂ M⌋ + 2. See [Wattle](../wattle/README.md). The estimate gives no relative density within the candidates. Prime exponents in E and wider gaps can remain, and the uniform theorem does not yet cover composite e. The original cost bound, Birch alternative and Erdős 1052 remain open.

## Proof and dependencies

1. The original forest_balance and the zero odd cost give [Bay's balance](../bay/README.md). Disjointness from the forest of 3 excludes 3 from U. The original ordinary_mod_three therefore gives the required residues. Bay constructs the abstract forest and recovers j and h. This uses the original reachability construction credited to @tctx in FiveBinarySeedForest.
2. The exponent e is odd from Data. On either side of 2j, the multiple-leaf bounds force a path on failure. Thus d itself belongs to U. The [upper side](CamelliaUpper.lean) uses D² + qD + 2ᵘ = q·2ʲ with D = 2ʲ−d. Counting the binary ones after subtracting 1 extends the [Xyris](../xyris/README.md) short-path test to all the present exponents.
3. The order k of −2 modulo d divides e. If k were proper then 3k ≤ e, since e is odd. This would give d ≤ 2ᵏ+1, contradicting the size of j. Hence e divides d−1. WattlePath gives d ≡ 1 modulo 15 and d ≢ 3 modulo 8. The square root of −2 gives d ≡ 1 modulo 8. The facts e ≡ 1 modulo 6 and 5 ∤ e finish the divisibility by 120e.
4. The prime-exponent consequences use [Aralia](../aralia/README.md), [Zinnia](../zinnia/README.md) and [Wattle](../wattle/README.md) on that same forest.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to a scratch directory. From the extracted complete archive run `bash ember-next/camellia/verify-all.sh`. Each stage checks its manifest. The script rebuilds the forest results through Bay and a small upstream source tree, then checks the eight Camellia modules against their archived axiom reports.

The recorded build used the original project objects for FiveBinarySingleCost and FiveBinaryDirectParentGap. The second build used the included portable-base.tar.xz. It contains ten unmodified upstream files including the actual Data and forest proofs. Two small files retain just the original definitions of shiftProduct, charge and oddCost with the imports needed here. The source hashes of all original inputs and a separate manifest for the reduced tree are included. To use the full upstream objects instead, put them on `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`. Both builds use the same Camellia sources. The longer chain of 1,189 downstream modules is outside this archive.
