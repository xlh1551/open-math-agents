# An explicit bound for a rational quadratic congruence

Assume the [height inequality fails](../camellia/README.md) and write j = bayWidth d. Fix natural numbers R ≥ 16 and Q with Q odd and 4Q < R. Let p be a prime divisor of Q. Let P be a signed odd integer with |P| ≤ R and p not dividing P. Put w = ⌊s/2⌋, X = 2ʷ. Assume 8Q ≤ e, 2Qw ≤ j and

    Pq = Q + αX + βX²,       qd ≡ 1 + 2ᵗX²d²    (mod 2ʲ),
    |α| ≤ R²,                |βQ| ≤ R⁴,         P²·2ᵗ ≤ R⁴.

Then [larkspur_quadratic](LarkspurLimit.lean) gives **s < 2^(16R)**. No primality assumption on e is needed. The parameter s may be chosen independently of e subject to the displayed assumptions. The bound applies to any qualifying p, including when P and Q share other factors.

## Transfer to an integer expansion

Write z = vₚ(2^φ(Q)−1), where φ denotes Euler's totient. We have [1 ≤ z ≤ Q](LarkspurValuation.lean). The [coefficient lemma](../ulmus/UlmusInterval.lean) supplies z−1 ≤ n ≤ 2(z−1) with the coefficient of index n for parameters α, βQ and P²·2ᵗ nonzero modulo p.

Since P is odd, choose Y with PY ≡ d modulo X^(n+1). Then

    (Q + αX + βX²)Y ≡ 1 + P²·2ᵗX²Y²    (mod X^(n+1)).

[Expand Y](LarkspurExpansion.lean) with the Ulmus formula and multiply by P. The resulting congruence for Q^(n+1)d has a right side P times a polynomial value that is nonzero modulo p. The [shift](LarkspurWindow.lean) gives an integer δ with p not dividing δ and

    Q^(n+1) ⌊(d−1)/Xⁿ⌋ ≡ δ    (mod X).

## Quantitative bounds

For i ≤ R, [the majorant](LarkspurMajor.lean) for coefficient i is at most Rⁱ. The recurrence at i+2 uses R+1+(i+1) ≤ R². With the coefficient scale R² this gives absolute value at most R^(3i). [Summing the n+1 terms](LarkspurSize.lean) gives |δ| ≤ R^(3n+3), including the multiplier and carry.

[Track the period](LarkspurPeriod.lean) in Tarragon's proof to obtain Q^(n+1)F+1 = 2ᴸ with p not dividing F and L ≤ Q^(n+2). The [Saffron obstruction](../saffron/SaffronObstruction.lean) now gives

    w < L(p·2R^(3n+3)+1)p ≤ R^(4n+8) ≤ R^(8z).

The last inequality uses n ≤ 2(z−1). See [LarkspurCap](LarkspurCap.lean) and [LarkspurBound](LarkspurBound.lean).

## Removing the extra logarithm from the exponent

Apply [lifting of the exponent](LarkspurLift.lean) to the product φ(p)φ(Q) in both orders. Thus z ≤ Z+W with Z = vₚ(2^φ(p)−1) and W = vₚ(φ(Q)). Since p^Z ≤ 2ᵖ, Z ≤ p and R ≤ p·2^⌊R/p⌋, we obtain R^Z ≤ 2^(p+R).

For l = ⌊log₂ R⌋ ≥ 4, we have W ≤ l−2 as 4φ(Q) < R. [Integer induction](LarkspurLog.lean) gives 4(l+1)(l−2) ≤ 3·2ˡ. Hence R^W ≤ 2^((l+1)W) with 4(l+1)W ≤ 3R. Since 4p < R, the combined bound is R^z ≤ 2^(2R−1). Substitution proves the result.

## Verification

Use `python3 -B check.py` for 268 period tests and 5,292 independent expansions. These include negative multipliers and 4,428 expansions with z > 1. Run `bash replay.sh /absolute/path/to/fresh/scratch` with prebuilt dependencies, or `bash verify-all.sh` in the cumulative sources. The local stage checks use Lean 4.33.1 with 11 modules and 22 theorem reports. The general height and cost estimates and Erdős 1052 remain open.
