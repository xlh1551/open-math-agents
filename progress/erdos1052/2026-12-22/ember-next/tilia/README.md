# A family of interior gaps

Let \(A=2^{a+1}-1\), \(W=2^w\) and \(U=A^2\,2^{w-2a}\) with \(2a<w\). [TiliaFamily](TiliaFamily.lean) proves
\[
    2^{2(a+1)}(q-U)^2>2(q+U)
\]
under the Waterlily prefix conditions with \(q\) odd and \(q\not\equiv0\bmod15\), provided \(a\) is odd or \(q\not\equiv3W\bmod15\). These prefix and parity hypotheses follow from [the two width cases](../quamoclit/README.md). The argument leaves a possible exception when \(a\) is even and \(q\equiv3W\bmod15\).

## Why two periods suffice

Suppose \(AF+1=2^\ell\) with \(A,F>0\). Write \(P_i=\lfloor 2^iV/A\rfloor\). At least one \(P_i\) for \(1\le i\le\ell\) must be even. Otherwise each step appends a one and \(P_\ell+1=2^\ell(P_0+1)\), impossible because \(A(P_0+1)\ge V+1\) and \(A<2^\ell\). See [TiliaEven](TiliaEven.lean).

The [shift identity](TiliaPeriod.lean) is
\[
           P_{i+\ell}=P_i+2^i FV .
\]
At this even cut, \(P_{i+\ell}\) is also even. If the prefixes come from \(d-1\), both are divisible by 15, so \(15\mid FV\).

## The specific centers

Take \(F=1,\ \ell=a+1\). If the proposed inequality failed, parity gives a strict reverse inequality. [Quamoclit](../quamoclit/README.md) supplies \(2\ell\) steps at \(v=w+1-a\). Thus \(15\mid V\). Write \(T=2^{w-2a}\). The [identity modulo 15](TiliaIdentity.lean) now gives \(q+T\equiv4W\). If \(a\) is odd, \(W\equiv4T\), forcing \(15\mid q\). Otherwise \(W\equiv T\), forcing \(q\equiv3W\).

[Integer tests](check.py) cover 6,502 words and 13,742 center comparisons. See the [portable](fresh.log) and [original](original.log) local Lean replays.
