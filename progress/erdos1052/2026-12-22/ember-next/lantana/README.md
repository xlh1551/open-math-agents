# Lantana | The logarithmic estimate near the midpoint

## Result

Let `FiveNoFive.Data n S` and `CamelliaFree n S d` hold. Set e = v₂(n), j = ⌊log₂ d⌋+1, h = bayHeight d, s = ⌊log₂ e⌋ and u = |e−2j|. For **any** factorization e = pr with p prime, [lantana_range](LantanaRange.lean) proves

    2^(u+r) ≤ 7p    implies    4h + s ≤ e + 15.

In particular the estimate holds for u+r ≤ ⌊log₂ p⌋+2. Equivalently a failure requires 7p < 2^(u+r) for every prime factor p. This is most useful for a large prime factor with a small cofactor. It applies on both sides of 2j=e. [Jade](../jade/README.md) gives stronger constants when e is prime. The general estimate, the cost bound and Erdős 1052 remain open.

## How the proof works

When r>1, [Kalmia](../kalmia/README.md) excludes p ≡ 5,7 modulo 8. In the other two classes it determines q exactly. Write A = 2ʲ, B = 2ᵘ, D = A−d, a = j−h, X = 2ᵃ, k = (e+u)/2−2h. The two sides share the identity

    A q = M D² + C + qD,    M X² = A 2^k.

| Side | M | C | t | m | b |
|---|---|---|---|---|---|
| 2j < e | B | 1 | max(u,r) | min(u,r) | t |
| 2j > e | 1 | B | u+r | 0 | r |

Set v = (t−m)/2. Then C = 2^(t−b), b is odd and b ≥ 7. By [LantanaShape](LantanaShape.lean) and [LantanaPhase](LantanaPhase.lean), Kalmia's exact identities become

    q = C + 2^m (2^v−χ)²,

where χ is +1 for p ≡ 1 and −1 for p ≡ 3 modulo 8. Also X ≤ D < 2X and C+qD < A. The resulting [bounds](LantanaBand.lean) are q−1 < 2^k (D/X)² < q, hence 2^k < q ≤ 2^(k+2).

The decisive extra condition is `Ivy (d−1)`. Each maximal run of ones in the binary expansion of d−1 has length divisible by four. [LantanaRun](LantanaRun.lean) and [LantanaGap](LantanaGap.lean) apply this after any zero. In particular, for 1 ≤ i ≤ a, if X ≤ 2^i(D−X) < 2X, then i ≡ 1 modulo 4. Thus D/X < 17/16 or D/X ≥ 3/2, excluding a whole interval of values for q.

- **Negative sign.** [Reduction modulo 5](LantanaFive.lean) and the parity of h leave three possible pairs of residues (v,k−t) modulo 4. The pair (1,2) contradicts size. The pair (0,1) forces v=0 and the forbidden interval. In the pair (3,0), C=1 and the formula for q forces X ≤ 2^v(D−X) < 2X, contradicting the run rule. See [LantanaNegative](LantanaNegative.lean).
- **Positive sign.** Size, the forbidden interval and k−t ≡ −v−2 modulo 4 leave two cases in [LantanaPositive](LantanaPositive.lean). When k=t, v ≡ 2 modulo 4 and b<v. This is the upper side. The odd root of the quadratic congruence for d agrees with (2^v−1)² modulo 2^(2v+2). It gives a run of length v−1, which is impossible by [LantanaUnique](LantanaUnique.lean).
- **The remaining positive case.** When k=t−2, v is a positive multiple of four and v<b. Put Y = 2^(a+1−v), Z = 2^(a−b) and N = 2X−Y. [lantana_transfer](LantanaError.lean) gives A q = M(N²+4XZ). The small error C+qD < YZ places D strictly between N+Z and N+2Z. The zero bits around the corresponding run in d−1 force b−v to be divisible by four. But b−v is odd. [LantanaHigh](LantanaHigh.lean) and [LantanaExclude](LantanaExclude.lean) finish this case.

[LantanaBoth](LantanaBoth.lean) combines the two signs. [LantanaData](LantanaData.lean) derives the size, path and divisibility hypotheses from the candidate. The prime-exponent case r=1 follows separately from Jade. [NEXT.md](NEXT.md) records proposals for further work.

## Verification

The 25 new modules produced 43 theorem reports. Each passed a clean replay against the portable base and another against original upstream objects. The complete archive includes the earlier modules. For a full rebuild, put built Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its dependencies on `LEAN_PATH`, use Lean 4.33.1, set `TMPDIR` to scratch space and run `bash ember-next/lantana/verify-all.sh` from the extracted root. Set `CAMELLIA_FULL_UPSTREAM=1` and supply the original upstream objects to use the other route. See Camellia for the scope of the portable base.
