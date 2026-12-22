# The only remaining relation between the binary exponents

Assume the upper-side data of [Aconite](../aconite/README.md). In particular \(q=W+z,\ z=1+2^v t,\ t\equiv7\bmod8\). A hypothetical failure with \(z^3\le2W\) must satisfy
\[
                 u=2v-1,\qquad t+1=2^{v-1}+2^v a
\]
for a natural number \(a\). See [BorageResonance](BorageResonance.lean).

## Proof

Write \(B=2^u,\ V=2^v,\ W=2^w,\ D=d-1\). The root congruence gives \(dD+B\equiv dVt\bmod W\). Odd cancellation shows \(2^{\min(u,v)}\mid D\). [BorageDivisor](BorageDivisor.lean) uses
\[
 d(D+B+B^2)+BD^2=(dD+B)(1+B)+B^2D
\]
to deduce
\[
 D+B+B^2\equiv Vt+BVt\bmod 2^r,\qquad
 r\le\min(w,u+2\min(u,v)).
\]

If \(u<v\), the number of trailing ones in \(D/B\) is \(\min(2u,v)-u\). This is odd, whereas legality forces a multiple of four. Equality \(u=v\) is also impossible, since \(u\) is odd and \(4\mid v\). See [BoragePhase](BoragePhase.lean) and [BorageOrder](BorageOrder.lean).

For \(u>v\), set \(l=u-v\), \(k=\nu_2(t+1)\), \(X=D/V\), \(S=P/(2V)\). [BorageShift](BorageShift.lean) and [BorageSquare](BorageSquare.lean) prove legality and the congruences
\[
                X+2^l\equiv t\bmod 2^u,\qquad S\equiv t+V/2\bmod V .
\]
If \(k\ne v-1\), then \(S\) ends with \(\min(k,v-1)\) ones. Thus \(k<v-1\) and \(4\mid k\). The run in \(X\) now forces \(l>k\). The bit-length estimate \(u\le n\) and \(v+k\le n\) give room to set \(r=u+v+k+4\). The first [Zizia exclusion](../zizia/ZiziaFirstCut.lean) yields a contradiction.

We are left with \(k=v-1\). If \(k\ne l\), the word \(X\) would have an odd run of length \(\min(k,l)\). Thus \(l=k=v-1\). The argument is in [BorageIndex](BorageIndex.lean) and [BorageResonance](BorageResonance.lean). The remaining step is to handle this equality case.

## Checks

Lean 4.33.1 with prebuilt dependencies. See the [portable replay](fresh.log), [original replay](original.log) and [integer check](check.py). The integer check lifts 25,744 even roots of the congruence, tests the expansion and compares run lengths. Fourteen examples reach the equality case under these partial tests. They need not satisfy the height-failure hypothesis.
