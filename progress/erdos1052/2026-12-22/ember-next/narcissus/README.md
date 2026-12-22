# Narcissus | Every odd residue modulo 16

Write e = v₂(n), s = ⌊log₂ e⌋ and h = `bayHeight d`. The height statements below assume [the restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`.

For **any threshold N** and **any odd t below 16**, [NarcissusUnbounded](NarcissusUnbounded.lean) proves there are infinitely many exponents e with the following properties.

- e ≡ t modulo 16.
- Every prime divisor p of e satisfies p > N and p ≡ 1 modulo 6.
- Whenever the witness hypotheses hold at e, **4h+s ≤ e+1** at every width.

The construction gives e = X²+X+1 with X and e both above any prescribed bound. The factor restrictions hold unconditionally. We have no existence theorem for witnesses with these exponents or for infinitely many primes of this form. The general goal 4h+s ≤ e+15, the cost estimate and Erdős 1052 remain open.

## Construction and proof

Let Pₐ be the product of all primes up to a. Increase N if needed to make it at least 3 and larger than the requested lower bound. Write P_N as 2M. The squarefreeness of the primorial forces M to be odd. [NarcissusHalf](NarcissusHalf.lean) chooses r from 0 through 7 with 9+2r(2r+1) ≡ t modulo 16. Put

    u = (8+rM) P_N
    y = ⌈u(u+1)/4⌉
    X = 4P_y + u
    A = P_y(4P_y + 2u + 1).

Then M² ≡ 1 modulo 8, so u ≡ 2r modulo 16. Since u is even, y also equals ⌊(u(u+1)+2)/4⌋. Also 24 ≤ 8N ≤ u ≤ y ≤ P_y. By [NarcissusShape](NarcissusShape.lean),

    A ≡ 2 modulo 4,    A ≥ 12y+60,
    e = X²+X+1 = 4A+u(u+1)+1 = 4A+4y ± 1.

In particular e ≡ 9+u(u+1) ≡ t modulo 16. Every prime up to N divides X, hence none divides e. For each prime p dividing e, X has order three modulo p since p > 3 and X³ ≡ 1 modulo p. Thus p ≡ 1 modulo 6. See [NarcissusFactors](NarcissusFactors.lean).

By the one-sided estimate in [MeadowsweetHeight](../meadowsweet/MeadowsweetHeight.lean), h ≤ A−1. Indeed h ≤ A+y, and h ≥ A would require h ≡ 1 modulo 4. This excludes A and A+1. For A+2 through A+y a prime divisor of the distance to A divides the candidate height, contradicting primality. Hence 4h+4y+3 ≤ e. As X ≤ 5P_y, we have e < 32P_y² ≤ 2^(4y+5). Thus s ≤ 4y+4, proving the bound in [NarcissusHeight](NarcissusHeight.lean). [NarcissusFamily](NarcissusFamily.lean) records the implication to the earlier `KerriaGood` property.

## Checks

Run `python3 -B check.py` here. The independent script tests 8,176 parameter choices and fully evaluates 40 examples up to 52,427 bits. In the latter examples it also tests divisibility by the first 300 primes. The universal statements about prime factors are Lean proofs.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. For the stage alone run `bash replay.sh /absolute/empty/directory` with dependencies through Meadowsweet on LEAN_PATH. The clean stage replays use prebuilt portable and original dependencies respectively. For a cumulative portable build run `bash verify-all.sh` with matching Mathlib. See [Kerria](../kerria/README.md) for the partial cache overlay. The supplement contains only Narcissus.
