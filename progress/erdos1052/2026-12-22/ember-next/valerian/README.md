# Valerian | Prime exponents near multiples of powers of two

Under the [restricted five-prime hypotheses](../camellia/README.md), use e = v₂(n), j = bayWidth d, h = bayHeight d, s = ⌊log₂ e⌋, u = e−2j. A failure means that a witness exists with 4h+s > e+15.

## Result

[ValerianEndpoint](ValerianEndpoint.lean) proves the following uniform statement. For any natural numbers B and b there is a threshold a₀ such that, whenever

    a ≥ a₀,    1 ≤ A ≤ B,    |e − A·2ᵃ| ≤ B,    e prime,

every failure satisfies **2j+s+b ≤ e**. Equivalently, the height estimate holds for all these exponents and widths satisfying e < 2j+s+b.

Thus the excess u−s must grow without bound for failures near any fixed finite set of multiples, with any fixed bound on the distance. This removes the offset limit of 15 in [Rue](../rue/README.md) for the eventual statement and allows more general centers. Rue still gives an explicit logarithmic gain in its range. Valerian does not compute a usable threshold or assert that failures exist. The unrestricted height estimate, the cost estimate and Erdős 1052 remain open.

## From below

Suppose e+c = A·2ᵃ with 1 ≤ c ≤ B. Assume for contradiction a failure with e < 2j+s+b. We have a−1 ≤ s ≤ a+B for a large enough. The [Ginger](../ginger/README.md) and [Xenon](../xenon/README.md) bounds imply

    u = a+r,    0 ≤ r ≤ B+b,    k ≤ 2^(b+1),    k ≡ 2 modulo 4.

The parity of u lets us write a = 2w+r+3 when a is large. Set X = 2ʷ. The signed Xenon equation gives, [exactly](ValerianShape.lean),

    q = Q + αX + βX²,      Q = ck+3,
    α = ±2^(r+3),          β = 2^(r+3) (2ʳ−Ak).

The sign is negative for e modulo 8 equal to 1 or 7, and positive for 3 or 5. Also 2ᵘ = 2^(2r+3) X². The [lower quadratic](ValerianQuadratic.lean) reads

    qd ≡ 1 + 2^(2r+3) X² d² modulo 2ʲ.

Since Q is odd and exceeds 1, [Ulmus](../ulmus/README.md) gives a K with w < K or j < Kw, once e ≥ 8Q. [ValerianUniform](ValerianUniform.lean) takes a common K over the finite choices of A,c,k,r and both signs. For

    a ≥ 8(B·2^(b+1)+3) + B + b + 6K + 4,

we have e ≥ 8Q and w ≥ K. Also a² ≤ 2ᵃ ≤ 2e ≤ 6j by the width bound for failures. Since a ≥ 6K and w ≤ a, this gives j ≥ Kw. Both alternatives are impossible. See [ValerianPrime](ValerianPrime.lean).

## From above

For A·2ᵃ ≤ e ≤ A·2ᵃ+B with a ≥ B+1, put w = ⌈s/2⌉. Then a ≤ s < a+B, so w ≤ a. Hence e modulo 2ʷ is at most B. [ValerianBelow](ValerianBelow.lean) uses the residue form of [Quinoa](../quinoa/README.md) to obtain the desired gain for a ≥ 2^⌈(5(b+B)+455)/18⌉. Taking the maximum of the thresholds proves both directions.

## Verification

Run `python3 -B check.py` for 210,925 signed quadratic identities, 7,722 upper offsets, 16,000 parameter bounds and 508 growth checks. The arithmetic tests use synthetic parameters and do not assume they represent witnesses.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Ulmus on LEAN_PATH. The eight modules and 14 theorem reports were replayed on prebuilt portable and original dependencies. For the cumulative portable build use `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Valerian.
