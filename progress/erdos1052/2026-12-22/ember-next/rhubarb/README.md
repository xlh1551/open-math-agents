# A gap around the first interior center

For a failure of the [restricted height bound](INDEX.md) put \(w=m-2\) and \(W=2^w\). [RhubarbBounds](RhubarbBounds.lean) proves
\[
                     (4q-9W)^2>36W\qquad(w\ge3).
\]
This removes a neighborhood of \(9W/4\) between the [two endpoint gaps](../pansy/README.md). It applies to either side of \(e=2j\).

## A two-bit check

Let \(U=9W/4\), which is even. The [phase argument](../quamoclit/README.md) gives odd \(q\), with \(q\bmod15\notin\{0,7,14\}\).

Suppose \(4(q-U)^2<2(q+U)\). The prefix theorem with \(A=3,\ v=w,\ L=2\) gives a prefix \(P=\lfloor4V/3\rfloor\) of \(d-1\), where \(V=3\cdot2^hW-q-U\). Since \(h\equiv1\pmod4\), \(V+q\equiv0\pmod{15}\). The [window check](RhubarbWindow.lean) considers \(4V=3P+r\) with \(0\le r\le2\). Only seven pairs of \(P\bmod240,r\) are legal. They force \(V\bmod15\in\{0,1,8\}\), a contradiction.

## From comparison to distance

Hence \(2(q-U)^2\ge q+U\), which implies \((q-U)^2>U\) when \(q>U\). For \(q<U\), [a separate cut](RhubarbBelow.lean) excludes \(25W<16q<36W\). It would give the even prefix \(2^{h+2}-6\equiv2\pmod{15}\), although every even prefix is divisible by 15. Thus \(16q\le25W\), enough for the [square gap](RhubarbGap.lean) since \(W\ge8\).

[Arithmetic tests](check.py) check the seven pairs and the inequalities for odd quotients at widths 3 through 17. Lean 4.33.1 checked the unbounded statement against local [portable](fresh.log) and [original](original.log) dependencies.
