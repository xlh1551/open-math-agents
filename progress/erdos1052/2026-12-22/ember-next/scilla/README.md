# A gap around the second interior center

For every [restricted failure](INDEX.md) with \(w=m-2\ge5,\ W=2^w,\ U=49W/16\), [ScillaBounds](ScillaBounds.lean) proves
\[
                    16(q-U)^2>q+U .
\]
It holds at every width meeting that condition.

## The extra modulus

[Reduction modulo seven](ScillaSeven.lean) shows that neither \(2^uD^2+1\) nor \(D^2+2^u\) can be divisible by seven. The identity \(dq\) equal to the appropriate numerator gives \(7\nmid q\) [on both sides](ScillaSides.lean).

Since \(U\) is even and \(q\) odd, equality is impossible. Suppose \(16(q-U)^2<q+U\). The [prefix comparison](../quamoclit/README.md) with \(A=7,\ v=w-1,\ L=5\) gives
\[
  V=7\cdot 2^{h+w-1}-q-U,\qquad P=\lfloor32V/7\rfloor .
\]
Since \(7\nmid V\), the remainder \(r=32V-7P\) is between one and six.

## Two consecutive prefixes

Both \(P\) and \(\lfloor P/2\rfloor\) must have one of 14 allowed residues modulo 240. The [finite check](ScillaWindow.lean) uses \(P\bmod480\) so that division by two preserves the full residue modulo 240. Only \((P\bmod480,r)=(123,3)\) is compatible with divisibility of \(7P+r\) by 32. This forces \(V\equiv12\bmod15\). But \(V+q\equiv3W\bmod15\) since \(h\equiv1\bmod4\), and [the phase restriction](ScillaAvoid.lean) excludes \(q+12\equiv3W\bmod15\).

[Arithmetic tests](check.py) cover the 21 cases modulo seven, all allowed pairs of prefixes and odd \(q\) between \(W\) and \(4W\) for \(5\le w\le17\). The [portable](fresh.log) and [original](original.log) Lean replays use prebuilt dependencies.
