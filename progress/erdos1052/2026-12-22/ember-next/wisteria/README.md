# Wisteria | A bound allowing the quadratic coefficients to grow

Let (e,d) be a [failure of the restricted height estimate](../poppy/PoppyData.lean) with j = bayWidth d. Fix an odd Q > 1 with prime divisor p. Put M = vₚ(2^φ(Q)−1) and D = 2(M−1).

## Result

[WisteriaQuadratic](WisteriaQuadratic.lean) gives a K depending only on Q and p. For arbitrary natural w,r,t and signed integers α,β assume

    X = 2ʷ,   e ≥ 8Q,   |α| ≤ 2ʳ,   |βQ| ≤ 2²ʳ,   t ≤ 2r,
    (Q + αX + βX²)d ≡ 1 + 2ᵗ X²d² modulo 2ʲ.

Then **w ≤ Dr+K or j < (D+1)w**. For M = 1 this gives w ≤ K whenever w ≤ j. [WisteriaUniform](WisteriaUniform.lean) gives common D,K for all odd Q between 3 and a fixed upper bound. The exponent e need not be prime.

## Two successive shifts

[Ulmus](../ulmus/README.md) expands the quadratic to an order N selected from [M−1,2(M−1)]. The coefficient b_N is nonzero modulo p, and N+1 is large enough to apply [Tarragon](../tarragon/README.md). If the available precision j is too short to reach this order then j < (N+1)w, giving the second conclusion.

Otherwise write L = 2ʳ and define f₀ = f₁ = 1 and

    fₙ₊₂ = fₙ₊₁ + fₙ + ∑ᵢ₌₀ⁿ fᵢ fₙ₋ᵢ.

[WisteriaCoefficient](WisteriaCoefficient.lean) proves |bᵢ| ≤ fᵢ Lⁱ. Thus after the first shift Y = ⌊(d−1)/2^(wN)⌋ we have RY ≡ y modulo 2ʷ for R = Q^(N+1), with p ∤ y and |y| ≤ U·2^(rN), where

    U = R + ∑ᵢ₌₀ᴺ Q^(N−i) fᵢ.

If w < rN the first conclusion already holds. Otherwise write H = rN and shift again, separating Y into its low H bits and its remaining digits. [WisteriaShrink](WisteriaShrink.lean) gives

    R ⌊Y/2ᴴ⌋ ≡ z modulo 2^(w−H),    p ∤ z,    |z| ≤ U+R.

Now the bound on z is independent of r. Tarragon bounds w−H in terms of Q,p,N only. [Taking the maximum](WisteriaMaximum.lean) over N gives the result. Applying it to multipliers that grow with the exponent is a separate step. The unrestricted height estimate and Erdős 1052 remain open.

## Verification

Run `python3 -B check.py` for 11,475 coefficient bounds and 3,375 examples with two successive shifts. The 2,847 examples with p ∤ b_N retain a nonzero residue after both shifts.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Valerian on LEAN_PATH. Clean replays of eight modules and 12 theorem reports used prebuilt portable and original dependencies. The cumulative portable build uses `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Wisteria.
