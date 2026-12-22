# Counting shifted words before the first repeated state

Let D > 1 be odd and coprime to |ξ|. Suppose Dd ≡ ξ modulo 2ᴶ with d positive, and let |ξ| < 2ᵃ. For a shift i between a and J put

    Yᵢ = ⌊(d−1)/2ⁱ⌋,    bᵢ = d−2ⁱYᵢ,    zᵢ = (D bᵢ−ξ)/2ⁱ.

Using d−1 gives 1 ≤ bᵢ ≤ 2ⁱ with no parity restriction on d. The [state construction](PrimroseChoose.lean) gives 0 < zᵢ < D and gcd(D,zᵢ) = 1. The strict bounds follow from coprimality after the [weak bounds](PrimroseState.lean). We have

    D Yᵢ + zᵢ ≡ 0 (mod 2^(J−i)),    2ⁱzᵢ ≡ −ξ (mod D).

## Two applications

Suppose S contains every length-m binary window of d−1, that is, Yᵢ mod 2ᵐ for every i ≥ 0. Write C = |S|.

1. If D ≤ 2ᵐ and J ≥ a+C+m, [PrimroseInitial](PrimrosePartial.lean) gives an exponent ℓ with 1 ≤ ℓ ≤ min(D,C) and D ∣ 2^ℓ−1.
2. In [the failure setting](../camellia/README.md), take D,G,T,ℓ as in [Osmanthus](../osmanthus/README.md), assume the Ivy condition on d−1 and T ≤ 2ᵐ. [PrimroseLimit](PrimroseLimit.lean) proves

       J < a + ℓ max(49,C) + m + 3.

The second application measures the length of the window using T, even when D is much larger.

## Proof

[Shifting](PrimroseShift.lean) gives zᵢ ≡ 2ʰ zᵢ₊ₕ modulo D. At positions a+ℓi the states therefore [agree modulo G](PrimroseSteps.lean) and no two are equal for 0 ≤ i < T. Equality would force a return before the exact period T. Equal m-bit words would force agreement modulo 2ᵐ as well. Since G is odd and G2ᵐ ≥ D, the two states would then be equal. So with room for C+1 words [the count](PrimrosePartial.lean) forces T ≤ C. For the first application use G = 1 with step one and T the least positive exponent giving a return modulo D.

For T ≥ 8, if all T states occur with at least three bits remaining, the T quotients ⌊zᵢ/G⌋ exhaust 0 through T−1 since the remainders are fixed. Odd G then [forces](PrimroseSweep.lean) a state with zᵢ ≡ −2D modulo 8. This gives Yᵢ ≡ 2 modulo 8, which [Iris](../iris/IrisWord.lean) excludes. Hence [a full cycle](PrimroseFull.lean) cannot fit.

For 2 ≤ T ≤ 7, choose a prime p dividing T. Use [Saffron](../saffron/SaffronSweep.lean) with Y = Yₐ, M = 1, N = 0, b = D−zₐ and F = (2^(ℓT)−1)/D. Osmanthus gives F > 1 and p ∤ F. Coprimality gives p ∤ b. A precision of ℓTp would force a shifted quotient plus one divisible by p, contrary to the [avoidance theorem](../saffron/SaffronAvoid.lean). Thus [J < a+49ℓ](PrimroseSmall.lean).

## Verification

The independent command `python3 -B check.py` tests 187 rational expansions with 7,973 states and all their prefixes. It detects the forbidden word in 166 full cycles and finds a divisibility collision in 21 small cases. The Lean replays check 9 modules and 19 theorem reports with prebuilt dependencies. Run `bash replay.sh /absolute/path/to/fresh/scratch` or use the cumulative `bash verify-all.sh` for a separate rebuild.
