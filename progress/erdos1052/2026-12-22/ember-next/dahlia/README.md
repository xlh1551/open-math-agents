# Dahlia | A uniform height bound for odd exponents

The new result removes the prime-exponent assumption in the uniform theorem of [Camellia](../camellia/README.md). It applies to the restricted five-prime support case of Erdős 1052.

## Concrete theorem

Assume `FiveNoFive.Data n S` and `CamelliaFree n S d`. In particular d > 1 divides 2ᵉ + 1, 3 ∤ d and the associated forest U = `forest (ordinary n S) d` has zero odd cost. Use the following quantities.

| Symbol | Definition |
|---|---|
| e | v₂(n), necessarily 1 modulo 6 by Data |
| j | ⌊log₂ d⌋ + 1 |
| h | The least odd integer at least j − ⌊log₂(2ʲ − d)⌋ |
| s, L | ⌊log₂ e⌋, ⌊log₂ M⌋ |
| N | Number of labels in U |

For every integer M ≥ 32, [dahlia_concrete](DahliaCandidate.lean) gives one exceptional set E = `dahliaBand M` independent of n, S and d, with

    |E|^76 ≤ 2^760 M^75,    equivalently    |E| ≤ 1024 M^(75/76).

For 100M < e ≤ 200M outside E,

    e ≤ 2j + 4L + 2    implies    4h + s ≤ e + 15.

More precisely, if the height bound fails outside E in that interval, [dahlia_candidate](DahliaCandidate.lean) forces all of the following with u = e − 2j.

- 4L + 3 ≤ u and u² < (2e − u)(s − 10).
- 4e < 9N² and e < 32s(j − h + 2 − N)².
- Every p ∈ U other than 2ʰ − 1 satisfies 20v₂(p+1) ≤ e + 14u + s + 4.

[The forest versions](DahliaForest.lean) hold for any odd e with a nonempty prime-labelled NettleForest whose root product divides 2ᵉ + 1. There j is the forest width and h is the cost of its least node. Camellia decodes these quantities from the concrete divisor. The earlier conclusion that d is prime with 120e dividing d − 1 on failure still holds for the concrete data, even in E.

The count concerns integer exponents. It gives no relative density estimate among eligible candidates. For L < 128 the definition includes the entire test interval in E, and the upper bound can remain numerically trivial well beyond this cutoff. Exceptional exponents and larger gaps remain open. The original cost bound, Birch alternative and Erdős 1052 are unresolved.

## Why composite exponents work

1. On failure Camellia gives a single path. Oddness ensures that 3 divides 2ᵉ + 1 and divides the complementary factor, since the root product d excludes 3. The path still obeys the [Wattle](../wattle/README.md) suffix constraints. The case 2j > e forces 2ᵘ < 2q with u = |e − 2j| and q the quotient in the upper identity. On the other side the same inequality is the case left over after treating 2q ≤ 2ᵘ.
2. In either left-over case, write 2c = e + u. The bound q·2^(2h) < 2^(c+6) gives q < 2ʳ for r = c + 6 − 2h. Failure implies 2r ≤ u + L + 4, and 2ᵘ < 2q gives u ≤ r. Thus u < M and q < 2^(L+5). With k = ⌊L/2⌋, either u < k and q < 2^(⌊3L/4⌋+3), or the last k bits of d − 1 restrict q. [DahliaRead](DahliaRead.lean) gives dq ≡ 1 on the lower side and d ≡ q on the upper side, modulo 2ᵏ. [DahliaSides](DahliaSides.lean) places both cases in the extra exceptional set.
3. For L ≥ 128 take t = ⌊5L/2⌋ and λ = 117/89. [DahliaWords](DahliaWords.lean) sharpens the union of Wattle readings to 251λᵗ, using 251·28 ≥ 60·117. The two extra sets of quotients are filtered at 2ᴹ. The short case has at most 2^(⌊3L/4⌋+3) possibilities. The other has at most 2^(L+5−k)·120λᵏ. Each is at most λᵗ since λ³ ≥ 2. Magnolia gives at most four exponents per quotient, and 4·(251+2) ≤ 1024. The power inequality follows from λ³⁸ ≤ 2¹⁵. [DahliaCard](DahliaCard.lean) handles L < 128 separately using 200M+1 ≤ 256M and M < 2¹²⁸.
4. Outside E a failure must have 2j < e and 2q ≤ 2ᵘ. [DahliaFailure](DahliaFailure.lean) then gives q ≥ 2ᵗ, 4h + 2t ≤ e + u + 4 and u ≥ 4L + 3. This supplies the hypotheses for the Xyris and Aralia bounds on N and the Zinnia bound on each internal cost.

## Replay

Use Lean 4.33.1 and built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/dahlia/verify-all.sh`. It checks the stage manifests and rebuilds the dependency chain including the portable upstream sources in [Camellia](../camellia/README.md). To use the full original upstream objects, add them to `LEAN_PATH` and set `CAMELLIA_FULL_UPSTREAM=1`.

The eight Dahlia files have 19 public theorem reports. The replay requires warning-free compilation and byte-identical axiom reports. The package covers the forest results through Dahlia. It omits the project's 1,189 downstream modules.
