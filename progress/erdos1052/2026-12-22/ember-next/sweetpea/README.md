# Negative residues of the divisor

Suppose a failure of [the restricted height bound](INDEX.md) has 2j ≤ e. Write u = e−2j and g = e+4−4h. The exponent e need not be prime. [SweetpeaWidth](SweetpeaWidth.lean) proves the following for all natural w, A and p.

    If u < 2w, w ≤ u, 2ʷ divides d+A and A ≤ 2ᵖ,
    then u < 4p+g and w < 3p+g.

In particular a long run of ones in the low bits of d cannot bring d too close to a multiple of 2ʷ. The proof only uses consequences of the lower-side equations, so it covers composite exponents as well.

## Why a smaller A cannot work

Set Y = 2ᵘ. From [the lower-side data](SweetpeaData.lean) we have odd u, d ≡ 1 modulo 8, D = 2ʲ−d and

    dq = 1 + YD²,     dq ≡ 1 + Yd²  modulo 2ʲ.

In particular dq ≡ 1 modulo 2ʷ and 2ʷ divides 1+Aq. Since 2Y divides 2^(2w), the product (d+A)(1+Aq) vanishes modulo 2Y. Using the second equation and the oddness of Ad², [the product identity](SweetpeaInverse.lean) gives

    d + A(2+Aq) ≡ Y  modulo 2Y.

Suppose B = A(2+Aq) < Y. Then A² ≤ B, so A < 2ʷ. At n = v₂(d+A) ≥ w, the number d−1 is congruent to 2ⁿ−1−A modulo 2^(n+1). The [separated block rule](../spirea/SpireaIsolate.lean) gives [A ≡ 0 or 1 modulo 3](SweetpeaSeparator.lean). At u+1 the same argument gives 3 ∣ Y−1−B, hence B ≡ 1 modulo 3.

But d ≡ 1 modulo 3 and Y ≡ −1 modulo 3. The exact equation gives [q ≡ 0 or 1 modulo 3](SweetpeaThree.lean). Thus B = A(2+Aq) cannot be 1 modulo 3. This proves [Y ≤ B](SweetpeaNegative.lean).

For u ≥ 3 we have q+2 < 2ᵐ with 2m = u+g. Hence 2ʷ ≤ 1+Aq < 2^(p+m) and Y ≤ B < 2^(2p+m). [Combining the exponents](SweetpeaLength.lean) gives both strict bounds. For u < 3 they follow from g ≥ 3.

## Checking

`python3 -B check.py` checks 365,011 modular inverses and negative representatives. All 784 cases with B < Y violate Ivy. The test includes 586 cases with legal bit strings. These are modular tests only. The Lean stage has 7 modules and 12 theorem reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with the prior dependencies or `bash verify-all.sh` for a cumulative replay.
