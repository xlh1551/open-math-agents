# Acacia · How close can a divisor of 2^e + 1 be to a power of two?

## A bound for every power

Let 1 < d < 2^e + 1 divide 2^e + 1. For any integer c ≥ 0 put D = |d − 2^c|. Theorem `acacia_distance` in AcaciaDistance.lean proves

    2^(4c) ≤ 32 · 2^e · D^4

unless e = 3u for some u ≥ 2 and (c,d) is one of

    (u, 2^u + 1)       (2u, 2^(2u) − 2^u + 1).

In particular, `acacia_all` gives a relative gap D/2^c ≥ 2^(-(e+5)/4) whenever 3 does not divide e. This covers composite exponents, both sides of e/2 and the midpoint. No hypothesis about forests or unitary perfect numbers enters this result. The exception is necessary. In AcaciaSharp.lean, `acacia_sharp` verifies that the two indicated numbers multiply to 2^(3u) + 1 and that both violate the bound when u ≥ 6. The disjunction allows some smaller values even if they meet the bound.

## Where the estimate comes from

For d f = 2^e + 1 and e = a + c with a < c, set u = c − a, B = 2^u. The elementary identity `yew_identity` in AspenArithmetic.lean gives an odd positive q with

    d + B f = 2 · 2^c + q
    |d − 2^c|² + B = d q
    B |f − 2^a|² + 1 = f q.

The last identity alone implies B ≤ q² when q > 1 (`acacia_bound`). Take X = B(2^a − f), Y = 1 and k = a + u. Then

    X² + q X Y + B Y² = q · 2^k.

Keep X and Y coprime and X + qY odd. The norm equation forces 2^min(k,u) to divide X. When k ≥ u write X = BZ and replace (X,Y,k) by (qZ + Y, −Z, k − u). This preserves both invariants. When k < u write X = 2^k Z. If Y is nonzero, odd q forces Z nonzero and

    2^k Z² + 2^(u−k) Y² = q(1 − ZY).

Squaring and using 1 ≤ |ZY| gives 4B(ZY)² ≤ 4q²(ZY)². If Y = 0, coprimality forces k = 0 and q = 1. AcaciaCore.lean and AcaciaDescend.lean check this descent over the integers.

For the terminal case q = 1 the descent also returns k = ut and X + Y + B max(t−1,0) ≡ ±1 modulo 2B. For u ≥ 2 and f > 1 this forces even t at entry. The gap between consecutive squares then forces a = u, and the distance equation fixes f = B + 1. See AcaciaNorm.lean, AcaciaUnit.lean and AcaciaPair.lean. For u = 1 the weaker bound B ≤ 2q² always suffices. AcaciaSides.lean converts that bound into the fourth-power estimate.

## Use in Left to Solve

* `acacia_height` applies the unconditional estimate to the numerical interval from `cedar_interval`. For 3 ∤ e, h ≤ c and 2^(c−h) ≤ 2^c − d < 2^(c−h+2), it gives 4h < e + 13.
* `acacia_divisor` gives a stronger **conditional** estimate above e/2. Put M = 2L + 2. If 100M < e and 4M² + M + 4 < e, then L · 2^c < D² under AcaciaInput e. This follows from e ≤ max(100q, 4q² + q + 4). There are no exceptional indices in this implication.
* `acacia_forest` obtains that input from just the two displayed Yew and Larch premises under failure of the Birch alternative. `acacia_from_aspen` also supplies it from AspenInput. The premises are explicit assumptions in the portable statement. No result here rules out the remaining forest configurations or resolves Erdős 1052.

The Acacia script needs only aspen-portable and acacia. The first eight modules, including the sharpness result, use just AspenArithmetic and Mathlib upstream.

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH, the built Mathlib and its packages on LEAN_PATH, and select scratch space with TMPDIR. From the root of the combined archive run

```bash
bash ember-next/acacia/verify-all.sh
```

The script checks each required manifest, compiles in a fresh directory and compares every axiom report with the archived copy. The permitted axioms are propext, Classical.choice and Quot.sound. The local audit.py also checks declaration coverage and rejects placeholders.
