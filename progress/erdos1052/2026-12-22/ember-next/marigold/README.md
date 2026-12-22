# Prime failures with a rational approximation to the exponent

Work under [the usual hypotheses](../camellia/README.md). Write e = v₂(n), s = ⌊log₂ e⌋, j = bayWidth d, h = bayHeight d and u = e−2j. Assume e is prime. A failure means 4h+s > e+15.

## Results

Take **any positive odd A**. For 0 < c ≤ 2ᴸ, the [positive-offset theorem](MarigoldPrime.lean) proves

    Ae ≡ c   (mod 2ˢ)    and    s ≥ 2^(256A)
    imply    5s + 18⌊log₂ s⌋ ≤ 5(u+L) + 437    on failure.

In particular [MarigoldHeight](MarigoldHeight.lean) covers Ae = 2ᵃ+c with 0 < c < A for every fixed A once s reaches that threshold. Here a ≥ s follows from [Gorse](../gorse/GorseFraction.lean). The size threshold is very large. For A ≤ 127, [Jacaranda](../jacaranda/JacarandaFraction.lean) gives this exact-form result without a threshold. The congruence formulation also allows A to grow through ⌊log₂ s / 256⌋.

For **any fixed signed integer c**, let b ≥ 0 and

    R = 16(A+1+(|c|+1)·2^(b+1)).

Then for Ae = 2ᵃ+c, [MarigoldSigned](MarigoldSigned.lean) proves u > s+b on failure once s ≥ max(|c|+1, 2^(16R)). In particular u−s tends to infinity along any such unbounded sequence of prime failures. This is conditional and makes no assertion about the existence of a sequence. The same implication holds with Ae ≡ c modulo 2ˢ and s ≥ 2^(16R) alone.

## Reducing the ratio

On failure the [Ginger record](../ginger/GingerData.lean) gives q+X+ek = 3+2ᵘ with |X| = 2^((u+3)/2) and 256q < 2ᵘ. Thus 2ᵘ < 2ek. For w = ⌊s/2⌋ and t = u−2w this gives 2ᵗ < 8k.

Suppose R ≥ 16, s ≥ 2^(16R), A ≤ R, 2k ≤ R and 4|3A−ck| < R. Choose P = A or −A so that

    P(q+X) ≡ Q    (mod 2ˢ),      Q = |3A−ck|.

Both P and Q are odd. [MarigoldDistance](MarigoldDistance.lean) proves these estimates and the congruence. [Induct on Q](MarigoldObstruction.lean). If Q = 1, [Kale](../kale/KaleRecord.lean) excludes the inverse at this precision. Otherwise choose a prime p dividing Q. When p divides P as well, [cancel p](MarigoldReduce.lean) and use the smaller Q.

## The remaining prime factor

For p not dividing P set Y = 2ʷ. Form

    α = −PX/Y,    β = (P(q+X)−Q)/Y².

The congruence gives integral coefficients. [MarigoldAlpha](MarigoldAlpha.lean) and [MarigoldBeta](MarigoldBeta.lean) prove |α| ≤ R², |βQ| ≤ R⁴ and P²·2ᵗ ≤ R⁴ using 2ᵗ ≤ 4R. [MarigoldShape](MarigoldShape.lean) gives Pq = Q+αY+βY² and qd ≡ 1+2ᵗY²d² modulo 2ʲ. The [width bounds](MarigoldWidth.lean) ensure that [Larkspur](../larkspur/README.md) applies, forcing s < 2^(16R).

This contradiction disposes of every reduced denominator. For c positive, if ck < 5A we may take R = 16A. Hence ck ≥ 5A, precisely the input for the [Jacaranda count](../jacaranda/JacarandaNegative.lean). For arbitrary signed c with u ≤ s+b, [Xenon](../xenon/XenonPrime.lean) gives k ≤ 2^(b+1), so the stated larger R suffices. The unrestricted height inequality, cost bound and Erdős 1052 remain open.

## Verification

Use `python3 -B check.py` for 682 synthetic arithmetic cases, including 258 negative offsets and 339 common-factor reductions. These test the reduction and coefficient estimates using odd exponents, without assuming a prime failure exists. Run `bash replay.sh /absolute/path/to/fresh/scratch` with prebuilt dependencies or `bash verify-all.sh` on the cumulative sources. The two local replays check 10 new modules with 21 theorem reports against prebuilt dependencies. The cumulative script is supplied separately for rebuilding.
