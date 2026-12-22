# The first coefficient that fails a divisibility test

Let Q be odd, ℓ > 0 and Λ = 2^ℓ−1 a multiple of Q. Fix a prime p dividing Q, and integers P, α, β, γ with p dividing neither P nor γ. Set θ = βQ. Use [the Ulmus coefficients](../ulmus/UlmusSeries.lean) of the series b = 1−αxb−θx²b+γx²b². This is a standalone divisibility result, independent of the hypothesis about a unitary perfect number.

## Statement

Take any integer w ≥ 0 and set

    Hₙ = Σᵢ₌₀ⁿ Q^(n−i) 2^(wi) bᵢ,    Δₙ = P Hₙ.

[NolanaDefect](NolanaDefect.lean) proves there exists n with 1 ≤ n ≤ 2ℓ−2 such that

    Q^(n+1) ∤ Λ Δₙ,    Q^(n+1) ∣ Λ Q²(n+2) Δₙ.

The denominator of Δₙ / Q^(n+1) in lowest terms therefore needs an extra factor beyond Λ. That factor divides Q²(n+2). This will control how far to extend the period ℓ.

## Proof

[Choose](NolanaFirst.lean) the first n with Q^(n+1) ∤ Λ P bₙ. Such an index exists because [Ulmus](../ulmus/UlmusInterval.lean) supplies some i from ℓ−1 to 2ℓ−2 with p ∤ bᵢ. Divisibility there would force p^ℓ ∣ Λ, contradicting 0 < Λ < 2^ℓ. The index is positive since Q ∣ Λ.

Write M = b*b for the Cauchy product. Apply the [Euler product rule](NolanaEuler.lean) to M and M*b, using [associativity](NolanaStar.lean). The [moment equations](NolanaMoments.lean) eliminate the triple product to give, for n ≥ 2,

    (n+4)Mₙ = −(n+1)αMₙ₋₁ − (n−2)θMₙ₋₂ + 4(n+1)bₙ.

Multiply by γ and substitute the defining recurrence without dividing by γ. The [result](NolanaRecurrence.lean) for n ≥ 4 is

    (n+2)bₙ = −(2n+1)αbₙ₋₁ − (n−1)(α²+2θ−4γ)bₙ₋₂
               −(2n−5)αθbₙ₋₃ − (n−4)θ²bₙ₋₄.

Multiply by Λ P Q². By minimality the terms on the right [are divisible](NolanaLate.lean) by Q^(n+1), using Q ∣ θ for the last two. For n = 3 use the original equation. For n ≤ 2 use Q ∣ Λ directly. This [restores divisibility](NolanaRepair.lean) after multiplying by Q²(n+2). A single power of Q can fail. For Q = 3, ℓ = 2, P = γ = 1, α = β = 0 we have n = 2, b₂ = 1 and 27 ∤ 36.

Finally the [Horner congruence](NolanaHorner.lean) cancels all terms with i < n modulo Q^(n+1) after multiplication by ΛP. Since Q is odd, 2^(wn) is a unit and the last term decides divisibility.

## Verification

Run `python3 -B check.py` for 22,113 moment identities, 20,475 recurrence identities and 5,010 first failures. These include 360 with n ≥ 4. The finite tests exercise the coefficient argument. The Lean proof also covers the transfer to Hₙ. Use `bash replay.sh /absolute/path/to/fresh/scratch` with prebuilt dependencies to check 9 modules and 20 theorem reports. The cumulative sources include `bash verify-all.sh` for a separate rebuild.
