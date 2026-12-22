# Meadowsweet | Arbitrarily long intervals with a triple logarithmic bound

Work under the [restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`. Write e = v₂(n), s = ⌊log₂ e⌋, h = `bayHeight d`. The central target is 4h+s ≤ e+15.

[MeadowsweetInterval](MeadowsweetInterval.lean) proves that for **every B and L** there is a t > B such that all exponents e = t, …, t+L satisfy

    4h + 3s + 4 ≤ e

at every width, whenever the hypotheses hold. [MeadowsweetResidues](MeadowsweetResidues.lean) allows the start of a run of length m to be a multiple of any given positive m. It also checks the inclusive interval from 405348645978110491718181312 to 405348645978110491718181376.

This is a conditional bound. Some exponents are already excluded by the witness hypotheses. The result neither produces witnesses nor proves the target outside the specified intervals. The cost estimate and Erdős 1052 remain open.

## Proof

1. Take y ≥ 64 and a prime q with y < q ≤ 2y. Put P = primorial y. By the Chinese remainder theorem [MeadowsweetCenter](MeadowsweetCenter.lean) constructs 0 < A < 16Pq with 16P dividing A and q dividing A+1. In particular A ≥ 16y. We can take y = q−1 with q an arbitrarily large prime.
2. The only possible prime height in [A−y,A+y] is A−1. If the distance from A is between 2 and y, **a prime factor of the distance** divides both A and the height. It is smaller than the height. A is even and A+1 has the proper divisor q. See [MeadowsweetGap](MeadowsweetGap.lean).
3. Suppose e ≤ 4A+4y. Fern's bound 4h ≤ e+1 gives h ≤ A+y. At h = A−1 we would have 13h ≥ 3e+40, so [LotusPhase](../lotus/LotusPhase.lean) forces h ≡ 1 modulo 4. But A−1 ≡ 3 modulo 4. Therefore **h ≤ A−y−1**. [MeadowsweetHeight](MeadowsweetHeight.lean) also proves a one-sided variant for A ≡ 2 modulo 4.
4. [MeadowsweetGrowth](MeadowsweetGrowth.lean) uses P ≤ 4ʸ and (256y)⁴ ≤ 2ʸ for y ≥ 64. Hence e < 256y·4ʸ and 4s < 9y. Taking 4A+3y ≤ e ≤ 4A+4y gives both **4h+7y+4 ≤ e** and **4h+3s+⌊y/4⌋+5 ≤ e**. The example uses y = 64, q = 71, A = 54·16P.

## Verification

Run `python3 -B check.py` from here for independent arithmetic checks of 155 choices of the center and 79,753 interval entries, including the two endpoints of each run. Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. For this stage run `bash replay.sh /absolute/empty/directory` with dependencies through Lotus on LEAN_PATH. The clean replays use prebuilt portable and original dependencies respectively. For the cumulative portable build run `bash verify-all.sh` with matching Mathlib. See [Kerria](../kerria/README.md) for the partial cache overlay. The supplement contains only Meadowsweet.
