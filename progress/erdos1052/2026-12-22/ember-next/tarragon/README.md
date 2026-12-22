# Tarragon | Periods for powers of an odd denominator

[Saffron](../saffron/README.md) limits the length of a congruence RY ≡ β modulo 2ʷ when RF+1 = 2ˡ and an odd prime p divides R but divides neither β nor F. A period with p ∤ F need not exist for a given R.

## Result

Take an odd Q with prime divisor p. Put L = φ(Q), Euler's totient, and z = vₚ(2ᴸ−1). For **every n ≥ z**, [TarragonExact](TarragonExact.lean) supplies a period for R = Qⁿ with p ∤ F. One can use l = LT, where T = Qⁿ/pᶻ.

Consequently for any fixed B there is a K depending only on Q, p, n and B such that the following holds for every [height failure](../poppy/PoppyData.lean) with p < 2ʰ−1. For every shift i and signed β with |β| ≤ B and p ∤ β,

    Qⁿ ⌊(d−1)/2ⁱ⌋ ≡ β modulo 2ʷ    implies    w < K.

[TarragonBound](TarragonBound.lean) proves this using K = LT·(2pB+1)·p. The threshold can be very large.

## The divisibility argument

Euler's theorem gives Q ∣ 2ᴸ−1. Each prime r dividing Q is odd, so the [lifting-the-exponent lemma](TarragonLift.lean) gives

    vᵣ(2^(LT)−1) = vᵣ(2ᴸ−1) + vᵣ(T).

The right side is at least vᵣ(pᶻ)+vᵣ(T) = vᵣ(Qⁿ). This proves [divisibility](TarragonDivides.lean) by Qⁿ. At r = p we have equality by definition of z, so the quotient is coprime to p. This accounts for the case z > vₚ(Q), where the original quotient can have an extra factor of p.

To apply this to prime exponents below a power of two we still need to produce a bounded numerator prime to p in the expansion of the quadratic congruence. The general height bound and Erdős 1052 remain open.

## Verification

Run `python3 -B check.py` for 2,110 periods covering 422 choices of (Q,p), including 57 with excess valuation. The test checks the residue of 2ˡ modulo pQⁿ. The proof uses Mathlib's `padicValNat.pow_sub_pow`.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Saffron on LEAN_PATH. Clean replays of four modules and six theorem reports used prebuilt portable and original dependencies. The cumulative portable build uses `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Tarragon.
