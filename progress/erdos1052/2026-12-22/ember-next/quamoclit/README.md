# Reading binary prefixes near an interior center

This step gives a general comparison for [Waterlily](../waterlily/README.md) and the modular restrictions that will be used at individual centers. Set \(W=2^{m-2}\). Let \(A>0\) and choose \(Q,U,v\) satisfying
\[
   A^2(2^v)^2q=4QUW .
\]
If \(Q\ne U,\ L\ge1,\ v+L\le2m+3\) and \(2^L|Q-U|^2<2(Q+U)\), define \(V=A2^{h+v}-(Q+U)\). [The prefix theorem](QuamoclitShift.lean) shows \(V\ge0\) and supplies \(t=j-h-(v+L)\) such that, for every \(0\le i\le L\),
\[
 \left\lfloor\frac{d-1}{2^{t+L-i}}\right\rfloor
 =\left\lfloor\frac{2^i V}{A}\right\rfloor .
\]

## Strict rounding

Let \(k=2^L,\ H=Q+U,\ B=kH,\ b=\lfloor(B-1)/A\rfloor\). Then \(Ab<B\le A(b+1)\), including when \(A\mid B\). Since \(H^2=4QU+(Q-U)^2\), the [integer comparison](QuamoclitBracket.lean) gives
\[
    (Ab)^2<4k^2QU<(A(b+1))^2.
\]
The left inequality uses \(k^2(Q-U)^2\le2B-k<2B-1\). The right one uses \(Q\ne U\). [One application](QuamoclitRead.lean) of the strict prefix rule now determines the cut at \(t\). Ordinary division by powers of two gives the other cuts.

## Phase information

[The lower calculation](QuamoclitResidue.lean) and [the upper calculation](QuamoclitUpper.lean) show that \(q\) is odd, \(q\bmod15\) avoids 0, 7 and 14, \(5\nmid q\), and \(q+12\not\equiv3W\pmod{15}\). The finite calculation uses \(j\bmod4\) and \(u\bmod4\in\{1,3\}\).

[Arithmetic tests](check.py) include 117,051 comparisons above the center, 112,287 below, 4,958 with \(A\mid B\) and 82,908 using the doubled scale. They check integer rounding independently of the assumptions on the original forest. See the local Lean [portable](fresh.log) and [original](original.log) replays.
