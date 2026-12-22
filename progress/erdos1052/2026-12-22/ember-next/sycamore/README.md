# A width bound for residues of either sign

Suppose the [restricted height bound](INDEX.md) fails and 2j ≤ e. Write u = e−2j and g = e+4−4h. For all natural w, A and p with u < 2w, w ≤ u and 0 < A ≤ 2ᵖ, [SycamoreWidth](SycamoreWidth.lean) proves

    d ≡ ±A  modulo 2ʷ    implies    w ≤ 3p+g+2.

The exponent e can be composite. For the negative sign [Sweetpea](../sweetpea/README.md) also gives u < 4p+g and w < 3p+g. The following argument treats the positive sign.

## Two isolated blocks

Let X = 2ʷ and Y = 2ᵘ. From the [lower-side data](../sweetpea/SweetpeaData.lean), q < 2ᵐ with 2m = u+g. We have dq ≡ 1+Yd² modulo XY. Since d ≡ A modulo X, [T = Aq−1 is divisible by X](SycamoreStep.lean). Take

    R = A(1−T+T²+A²Y).

This is [positive and at most 2^(3p+u+g+1)](SycamoreSize.lean), using 1+T² ≤ (Aq)². Multiplication by q gives [the exact expansion](SycamoreCubic.lean)

    qR = 1 + A²Y + T³ + TA²Y.

Both final terms vanish modulo XY, since Y divides X². Cancelling the odd q gives d ≡ R modulo XY.

Suppose w > 3p+g+2. Then 2(A−1) < X and 2(R−1) < XY. Both [separated low blocks](SycamoreFifteen.lean) of d−1 are divisible by 15. In particular A ≡ R ≡ 1 modulo 3. But u is odd, so Y ≡ −1 and R ≡ T²−T modulo 3. This is [never 1](SycamoreMismatch.lean). [SycamorePositive](SycamorePositive.lean) combines these facts.

## Checks

Run `python3 -B check.py` for 91,136 cubic congruences including 256 exclusions, and a further 865 exclusions constructed with prescribed A > 1. The script tests the arithmetic and does not assert that a numerical instance arises from a unitary perfect number. The local Lean stage has seven modules and eight theorem reports. Use `bash replay.sh /absolute/path/to/fresh/scratch` with earlier dependencies or `bash verify-all.sh` for a cumulative replay.
