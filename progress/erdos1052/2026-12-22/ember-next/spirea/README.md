# The low remainder cannot be a unit

Write u = 2w+t with t odd, and set X = 2ʷ, C = 2ᵗ. Use the lower equation

    dq ≡ 1 + 2ᵘd²  modulo 2ʲ,

with d positive and d−1 satisfying [Ivy](../ivy/IvyWords.lean). Suppose q < 2ᵐ, 2m = u+g and 3w ≤ j. [SpireaUnit](SpireaUnit.lean) proves

    w ≥ g+t+3    implies    q ≢ 1  modulo 2ʷ.

If also q ≡ 1 modulo 8 then [every signed representative](SpireaSigned.lean) Q of q modulo 2ʷ has odd absolute value greater than one. [SpireaLower](SpireaLower.lean) checks the room condition and the application to the [Ginger record](../ginger/GingerData.lean) in the restricted height problem.

## An isolated block

If z satisfies Ivy and z ≡ x modulo 2ⁿ with 2x < 2ⁿ, then [3 divides x](SpireaIsolate.lean). For n positive, write z = x + 2ⁿv. The bit at position n−1 is zero. By [Lantana](../lantana/LantanaRun.lean), v satisfies Ivy, so z and v are both divisible by 3. The claim follows. The n = 0 case forces x = 0.

## Why the unit is impossible

If q = 1 + aX, then d ≡ 1 modulo X. Thus the original equation reduces to dq ≡ 1 + CX² modulo X³. [Multiplying out](SpireaCubic.lean) and cancelling q gives

    d−1 ≡ XY  modulo X³,     Y = (a²+C)X−a.

Here a < 2^(m−w), hence a² ≤ 2^(g+t). The assumed bound on w gives 2(a²+C) < X. In particular 0 ≤ 2XY < X³, so 3 divides XY.

On the other hand C ≡ −1 modulo 3. If 3 divides a then Y ≡ −X modulo 3. Otherwise a² ≡ 1 and Y ≡ −a. In both cases [3 cannot divide XY](SpireaModulo.lean), a [contradiction](SpireaExclude.lean). This proof does not require a small residue for e.

## Checks

`python3 -B check.py` tests 1,603 isolated blocks and 62,114 cubic residues by modular inversion. The local Lean stage has seven modules and nine theorem reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with the previous dependencies or `bash verify-all.sh` for a cumulative replay.
