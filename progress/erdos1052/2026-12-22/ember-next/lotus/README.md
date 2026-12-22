# Lotus | A stronger bound for the least height

Under the [restricted five-prime hypotheses](../camellia/README.md) `FiveNoFive.Data n S` and `CamelliaFree n S d`, put e = v₂(n), s = ⌊log₂ e⌋ and h = `bayHeight d`. Write Pᵧ for the primorial through y and Qᵧ for the product of primes through y that are 3 modulo 4. The central target is 4h+s ≤ e+15.

## Results for all widths

- [LotusSaving](LotusSaving.lean) proves **4h+4y+5 ≤ e** whenever 16Qᵧ divides e−1 and 52y+225 ≤ e. Without the size condition, either this bound holds or 13h < 3e+40.
- [LotusLog](LotusLog.lean) converts this into **4h+2s+5 ≤ e+2v** when e < 2^(2y+v+1), with v a natural number. In particular **4h+2s ≤ e+7** at e = 80Pᵧ+1 for y ≥ 9, by y ≤ Pᵧ ≤ 4ʸ.
- [LotusExample](LotusExample.lean) proves **E = 243Q₂₅₆·2³²²+1 is prime**. [LotusHeight](LotusHeight.lean) proves ⌊log₂ E⌋ = 511, E ≡ 1 modulo 6, and **4h+1029 ≤ e** whenever e = E. Equivalently 4h+2s+7 ≤ e at this prime.

The primality statement is unconditional. The height estimates require the two hypotheses above. This gives no existence theorem for witnesses with the specified exponents. The general height bound, the cost estimate and Erdős 1052 remain open.

## Why the saving holds

[LotusPhase](LotusPhase.lean) works directly at 13h ≥ 3e+40. A second leaf contradicts one of the two multiple-leaf bounds, depending on whether twice the width is above e. On the resulting single path the restriction modulo 5 at the least node 2ʰ−1 forces h ≡ 1 modulo 4. This argument needs no failure of the central target.

Since e ≡ 1 modulo 16, the integer b = (e−1)/4−h is 3 modulo 4. The bound 4h ≤ e+1 ensures b ≥ 0, and 13h ≥ 3e+40 gives b < h. A prime p ≡ 3 modulo 4 divides b by [KerriaFactor](../kerria/KerriaFactor.lean). If p divided e−1 = 4(h+b), it would divide the prime h, impossible since p ≤ b < h. Thus p > y and 4h+4y+5 ≤ e. In the remaining case 13h < 3e+40 the claimed inequality follows from the size condition on e.

## Checking the prime example

[LotusPower](LotusPower.lean) justifies binary modular exponentiation. [LotusPrime](LotusPrime.lean) gives the order argument. For an odd N > 2 suppose a^(u·2ʳ) ≡ −1 modulo N and N < (2^(r+1))². For any prime p dividing N the order of aᵘ modulo p is exactly 2^(r+1), so p−1 is divisible by 2^(r+1). A composite N would have a prime divisor at most √N. At E take r = 321, u = 243Q₂₅₆ and a = 13. Lean computes the product and the congruence with `decide +kernel`.

## Reproduction

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. See [Kerria](../kerria/README.md) for the optional overlay for a partial Mathlib cache. Run `bash replay.sh /absolute/empty/directory` here with prebuilt dependencies through Kerria on LEAN_PATH. The two clean stage replays use portable and original dependencies respectively. For the cumulative portable build run `bash verify-all.sh` with pinned Mathlib available. The supplement contains only Lotus.

Run `python3 -B check.py` from this directory to check the prime certificate, 248 instances of the primorial estimates and 81,273 examples of the missing prime argument using independent integer arithmetic.
