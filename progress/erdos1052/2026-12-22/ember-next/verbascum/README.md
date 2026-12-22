# A bound on the first run of ones

For a [restricted failure](INDEX.md), write \(w=m-2,\ W=2^w,\ X=2^{j-h},\ D=2^j-d\). Take \(a,b\ge0\) and \(A=2^{a+1}-1\). [The combined theorem](VerbascumBounds.lean) assumes
\[
      AX\le2^aD,\qquad 2^b(2^aD-AX)\le X.
\]
Then **\(2b\le m\)** unless all four conditions hold
\[
   2a<w,\qquad a\ge4,\qquad a\text{ even},\qquad q\equiv3W\bmod15.
\]
These inequalities apply when \(d-1\) begins with \(h-1\) ones, the mandatory zero, \(a\) more zeros and at least \(b\) ones within its next \(j-h\) bits. Indeed \(d-1\) complements the \(j\) bits of \(D\). The theorem works directly with the inequalities and includes equality at either edge.

## Boundary comparisons

[Urena](../urena/README.md) gives \(2a<w+2\) and bounds the quotient distance above the center. At \(a=0\) and \(b>0\), \(D\le3X/2\), so \(2(D+X)\le5X\). Hence \(2^{b+1}(q-W)\le5W\). The [lower endpoint square gap](../pansy/README.md) implies \(2b\le w+2\) by [the zero case](VerbascumZero.lean).

At \(w=2a\), the difference \(q-A^2\) is a positive even integer, giving \(b\le a+1\). At \(w=2a-1\), \(2q-A^2\) is positive and odd. If it were one, [the doubled comparison](VerbascumHalf.lean) and [Tilia](../tilia/README.md) would give \(2q+1\equiv4\cdot2^{2a}\bmod15\), forcing \(4\cdot2^a\equiv3\bmod15\). This is impossible modulo three. Thus the difference is at least three, giving \(b\le a\). See [both boundary estimates](VerbascumEdge.lean).

## Interior comparisons

When \(1\le a\) and \(2a<w\), write \(U=A^2 W/2^{2a}\), \(z=q-U>0\). Then \(2^{a+b}z\le4W\). Any inequality \(2^Lz^2\ge2(q+U)>8W\) implies \(2(a+b)\le w+L\). [The three cases](VerbascumWide.lean) use \(L=2\) at \(a=1\), \(L=5\) at \(a=2\), and \(L=2a+2\) in the remaining nonexceptional cases. This proves the sharper \(2b\le w\) and \(2b\le w+1\) in the first two interior cases.

[Combination](VerbascumCombine.lean) and [specialization to the two width cases](VerbascumSides.lean) use the same hypotheses. The exception and the general height inequality remain open.

[Arithmetic tests](check.py) use synthetic quotient data through \(w=17\). Three examples pass the exceptional-phase test with a long run. They are not witnesses to failure. See both [portable](fresh.log) and [original](original.log) local replays.
