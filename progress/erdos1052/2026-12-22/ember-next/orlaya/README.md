# A forced chain of primes

Write \(j=\mathrm{bayWidth}(d),\ h=\mathrm{bayHeight}(d),\ L=j-h,\ u=|e-2j|,\ g=e+4-4h\) and \(E=(3e+u)g-2u^2+12u\). Suppose the restricted inequality fails, \(2g<u\), and
\[
               a\le L,\qquad 2^{a+1}E\le5e.
\]
Then [every label](OrlayaPrime.lean)
\[
       \left\lfloor\frac{d-1}{2^{L-i}}\right\rfloor+1
        =2^i(2^h-2)+1\qquad(0\le i\le a)
\]
is prime. In particular this is a Cunningham chain of the second kind starting at \(2^h-1\).

## The cut and the divisibility condition

Put \(D=2^j-d,\ X=2^L,\ K=2^k\). By [Nigella](../nigella/README.md), \(5e(K-q)<KE\). If \(2^a(2X-D)\ge X\), multiplying \(D\le2X\) by the upper bound for \(2^aD\) gives \(2^aD^2+2X^2\le4\cdot2^a X^2\). The band inequality \(4qX^2<KD^2+4X^2\) and [integer rounding](OrlayaBand.lean) imply \(2^{a+1}(K-q)\ge K\), a contradiction. When \(a+1>k\) this uses the strict cap \(q<K\).

Therefore \(2X-D-1<2^{L-a}\). [Division](OrlayaCut.lean) gives the stated formula. The path theorem of [Saffron](../saffron/SaffronPath.lean) writes each label as a power of two times a node or one. Oddness and the lower bound exclude all but prime nodes.

Assume also \(a+2\le h\). [The growing divisor](OrlayaDivisor.lean) is \(2^b\mid h-1\) for **every** \(2^b\le a+2\). Indeed, if \(h-1=tn\) with \(n\) odd and \(2t\le a+2\), then \(2^t+1\) divides \(2^{h-1}+1\) and \(2^{2t}-1\). It therefore divides the label with \(i=2t-2\), yet it is a proper factor. This proof works for composite \(2^t+1\) too.

[Tests](check.py) checked 238,110 prefix equalities, 7,986 rounding cases with \(q<K\), and 2,986 proper factors. Another 1,612 rounding cases had \(q=K\) and fell outside the hypothesis. See [portable](fresh.log) and [original](original.log) replays.
