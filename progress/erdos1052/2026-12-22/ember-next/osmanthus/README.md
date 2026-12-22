# The exact period after cancellation

Take a positive ℓ with Q ∣ Λ = 2^ℓ−1, with Q odd. In [Nolana](../nolana/README.md) choose the first failing index n, and write Δ for the corresponding signed Horner numerator. Cancel the fraction Δ / Q^(n+1) to ξ / D. Set G = gcd(D,Λ) and T = D/G.

## Main result

[OsmanthusExpansion](OsmanthusExpansion.lean) proves, under the quadratic congruence and size hypotheses there,

    1 ≤ n ≤ 2ℓ−2,     D ∣ Q^(n+1),     T > 1,     T ∣ Q²(n+2),
    gcd(D,|ξ|) = 1,   Dd ≡ ξ (mod 2^((n+1)w)).

If R < 2ᵃ bounds the coefficients as in [Larkspur](../larkspur/README.md), the reduced numerator satisfies |ξ| < 2^(nw+(3n+3)a+1).

The [period statement](OsmanthusPeriod.lean) for these parameters is exact. For every positive i,

    D ∣ 2^(ℓi)−1    if and only if    T ∣ i.

Thus T is the multiplicative order of 2^ℓ modulo D. For every prime p dividing T, the quotient F = (2^(ℓT)−1)/D is greater than 1 and coprime to p. No minimality of ℓ is required.

## Proof

[Cancel](OsmanthusReduction.lean) the common gcd of the original numerator and denominator. It is odd, so the congruence retains its full precision. Nolana then gives D ∤ Λ and D ∣ ΛQ²(n+2). Write Λ = GH. Since gcd(T,H) = 1, the [extra factor](OsmanthusExtra.lean) T divides Q²(n+2).

Every prime r dividing D divides Q and hence Λ. The lifting formula from [Tarragon](../tarragon/TarragonLift.lean) gives vᵣ(2^(ℓi)−1) = vᵣ(Λ)+vᵣ(i). This suffices for D to divide when T ∣ i. Conversely, if r divides T, it cannot divide H, so vᵣ(Λ) = vᵣ(G). [Comparing valuations](OsmanthusOrder.lean) forces vᵣ(T) ≤ vᵣ(i). At i = T the valuations are equal at every such r, proving the coprimality claim. Finally [OsmanthusQuotient](OsmanthusQuotient.lean) uses D ≤ TΛ < 2^(ℓT)−1.

This identifies a period needed to count shifted binary words. It makes no further claim about the height of a failure.

## Verification

Run `python3 -B check.py` to check 5,520 synthetic expansions, including 428 cancellations and 382 with T < 8. The script tests exact order at every maximal proper divisor of T and the quotient at every prime of T. The local Lean replays check 7 modules and 14 theorem reports with prebuilt dependencies. Use `bash replay.sh /absolute/path/to/fresh/scratch` or the cumulative `bash verify-all.sh` for a separate rebuild.
