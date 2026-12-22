# Low bits of the quotient at every split

For a prime exponent e in a putative height failure, let j = bayWidth d, h = bayHeight d, u = e−2j and g = e+4−4h. The quotient q in the [Ginger record](../ginger/GingerData.lean) satisfies

    dq = 1 + 2ᵘ(2ʲ−d)²,      q < 2ᵐ,      2m = u+g.

[StarwortPrime](StarwortPrime.lean) proves that **for every split u = 2w+t** and every signed integer δ with q ≡ δ modulo 2ʷ and |δ| ≤ 2ᴸ, putting S = ⌊w/(g+t+1)⌋ gives

    324⌊log₂ S⌋ ≤ 16888 + 295(L+5).

Use Lean's convention log₂ 0 = 0. Thus when g and t are bounded and w grows, neither the low w bits nor their negation modulo 2ʷ can remain bounded. There is no small-offset assumption on the exponent e. The estimate still allows large residues. [StarwortBound](StarwortBound.lean) gives the lower-side version with explicit hypotheses and no primality assumption on e.

## Separating two different lengths

Let A = L+5, H = 2(g+t+1), so S = ⌊2w/H⌋. For S ≤ 1 the claim is immediate. Otherwise [Spirea](../spirea/README.md) gives Q = |δ| > 1 odd. Taking P to be the sign of δ, we have

    Pq = Q + α2ʷ,      Q < 2^(A−2),      |α| ≤ R = 2^(AH−1).

The [coefficient bound](StarwortCoefficient.lean) uses q < 2ᵐ. Crucially, the word count depends on A alone. We allow AH bits in the expansion, since α may be large and need not be a unit at each prime of Q. This is why the [Osmanthus expansion](../osmanthus/OsmanthusExpansion.lean) applies here without the stronger coprimality condition from Senna.

Write C(v) for the number of [Quill samples](../quill/QuillSamples.lean) at length v. If ⌊S/2⌋ < 2A−2+C(A−2), [the short case](StarwortWindows.lean) gives the required Quercus estimate directly. Otherwise [Primrose](../primrose/PrimrosePartial.lean) gives a period ℓ bounded both by Q and by C(A−2). In particular Hℓ ≤ w. The [area estimate](StarwortTime.lean) uses the Iris inequalities 146u < e and 2u² < (3e+u)g to obtain 2ℓw ≤ j. This leaves enough bits for the expansion.

The [second word count](StarwortCharge.lean) has length n = 2(A−2)+2+⌊log₂ ℓ⌋ ≤ 3A. Charging the coefficients at AH bits gives

    2w ≤ ℓ(34AH + 2C(n)).

Dividing by H gives S ≤ ℓ(34A + 2C(n)). This is the [Quercus hypothesis](../quercus/QuercusWindows.lean), so the [two-count logarithmic estimate](../quercus/QuercusQuill.lean) applies. [StarwortLower](StarwortLower.lean) supplies the input hypotheses at each split.

## Checks

`python3 -B check.py` tests 3,640 cases of the area inequality and 18,200 combinations of the two lengths. The period bound in this test takes the minimum of the denominator and sample bounds. The Lean stage has 7 modules and 11 reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with the previous dependencies or `bash verify-all.sh` for the cumulative chain.
