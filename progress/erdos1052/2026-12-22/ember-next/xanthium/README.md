# Xanthium | Exponentially growing multipliers

Use the [restricted five-prime hypotheses](../camellia/README.md). Write e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋ and u = e−2j. A [failure](../poppy/PoppyData.lean) means there is a witness with 4h+s > e+15.

## Main theorem

Fix any nonnegative integers B and b. [XanthiumMultiplier](XanthiumMultiplier.lean) proves there are constants D and C such that, for every failure with **prime e** and u ≤ s+b,

    A ≥ 1,  |e−A·2ᵃ| ≤ B    imply    a ≤ D⌊log₂ A⌋ + C.

There is no upper bound on A in the hypothesis. In particular [XanthiumPolynomial](XanthiumPolynomial.lean) gives these two consequences.

* For some H ≥ 1 and all sufficiently large a, every failure at a prime e with 1 ≤ A ≤ 2^⌊a/H⌋ and |e−A·2ᵃ| ≤ B must have **e > 2j+s+b**.
* For every fixed natural t, the same conclusion holds for 1 ≤ A ≤ aᵗ once a is large enough.

Equivalently, at the indicated exponents and widths e ≤ 2j+s+b, the target 4h+s ≤ e+15 holds. This strengthens [Valerian](../valerian/README.md), which required A to stay bounded. H and the thresholds depend on the parameters. No practical numerical cutoff is computed.

## The two sides

For e+c = A·2ᵃ, 0 ≤ c ≤ B, [XanthiumArithmetic](XanthiumArithmetic.lean) proves the stronger divisibility statement

    2ᵃ ∣ e+c    implies    (D+1)a ≤ Ds+C

under the prime and width hypotheses. In the nontrivial range e ≥ 2^(a−1) and u = a+r. The inequality s+3 ≤ u gives A ≤ 2ʳ. Put P = (B+1)·2^(b+1)+3. Then k and Q = ck+3 are at most P, where k comes from Xenon's equation.

If a ≥ r+3 write a = 2w+r+3. The [Valerian identity](../valerian/ValerianShape.lean) has α = ±2^(r+3), β = 2^(r+3)(2ʳ−Ak) and t = 2r+3. With R = r+P+3, [XanthiumCoefficient](XanthiumCoefficient.lean) bounds |βQ| by 2^(2R). We also have |α| ≤ 2ᴿ and t ≤ 2R.

[Wisteria](../wisteria/README.md) gives common D₀,K such that w ≤ D₀R+K or j < (D₀+1)w. For a large enough, a² ≤ 2ᵃ ≤ 2e ≤ 6j excludes the second alternative. Thus

    a ≤ (2D₀+1)r + 2D₀(P+3) + 2K + 3.

The same estimate holds directly if a < r+3. Substitute r = u−a ≤ s+b−a and absorb the smaller a into the constant. Since e ≤ A·2ᵃ gives s ≤ a+⌊log₂ A⌋, the multiplier bound follows.

For e−c = A·2ᵃ, 0 ≤ c ≤ B and c < e, [XanthiumAbove](XanthiumAbove.lean) applies the Quinoa residue bound with w = ⌈a/2⌉. This gives the absolute estimate

    a < 2^⌊(5(b+B)+455)/18⌋ · 2.

The general height inequality, cost estimate and Erdős 1052 remain open. These implications do not assert that any failing witness exists.

## Verification

Run `python3 -B check.py`. It checks 25,280 parameter tuples, 50,560 signed equations, 73,175 slope estimates and 12,288 thresholds. The parameters are synthetic.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Wisteria on LEAN_PATH. Eight modules and 13 theorem reports were replayed with prebuilt portable and original dependencies. The cumulative portable build uses `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Xanthium.
