# Two exclusions for pairs of binary prefixes

This is a step toward the upper-side cubic bound. [Yam](../yam/README.md) proves the fourth-power bound unconditionally under the height-failure hypothesis. The results here are conditional on the displayed prefix equations.

## A common finite test

[Oxalis](../oxalis/README.md) confines each shifted legal word modulo 240 to 14 residues. Let \(x,y\) be multiples of 15 and assume \(0<J\le G\) and \(G\mid x+y+J\). The quotient
\[
b=\frac{x+y+J}{G}=\left\lfloor\frac{x}{G}\right\rfloor+
\left\lfloor\frac{y}{G}\right\rfloor+a
\]
has \(a=1\) or \(2\). If both floor residues belong to that list, none of the following pairs \((b\bmod15,b\bmod16)\) is possible.
\[
             (10,1),\quad(10,15),\quad(4,1),\quad(4,9),\quad(2,4).
\]
[ZiziaTable](ZiziaTable.lean) checks the 392 possibilities by kernel reduction. [ZiziaCarry](ZiziaCarry.lean) proves the quotient statement, and [ZiziaObstructions](ZiziaObstructions.lean) applies it in two forms.

## The two applications

1. Put \(V=2^v,R=2^k,B=2^u\), with \(v,k\) positive multiples of four, \(v+k<u\) and \(u\) odd. Set \(G=BVR,J=BV+B+1,K=B/(VR)\). [ZiziaFirstCut](ZiziaFirstCut.lean) assumes legal words \(D,Y\), an odd \(c\) with \(t+1=Rc\), and
\[
 D+B+B^2\equiv Vt+BVt,\qquad Y+1+Vt\equiv0\pmod {16G}.
\]
The odd prefix \(\lfloor Y/(VR)\rfloor\) forces \(c\equiv1\bmod16\). Thus \(D+Y+J+GK\equiv G\bmod16G\). [ZiziaRows](ZiziaRows.lean) and [ZiziaFirstSum](ZiziaFirstSum.lean) give one of the first four forbidden pairs.
2. For \(4\mid v,\ v\ge4\), set \(U=2^{v-1}\), \(G=U^3/4\), \(J=1+2U^2-U\). Suppose \(t+1=U+2U^2b'\). [ZiziaLastCut](ZiziaLastCut.lean) assumes the two multiples of 15 and the two prefix restrictions, with \(x\equiv t+Ut^2,\ y+1+t\equiv0\bmod16G\). By [ZiziaLastSum](ZiziaLastSum.lean), \(x+y+J\equiv4G\bmod16G\). This gives the fifth pair since \(G\equiv8\) and \(J\equiv1\bmod15\).

The next step is to derive the inputs from a hypothetical small cubic gap. These exclusions alone leave that implication open.

## Checks

Lean 4.33.1, local prebuilt dependencies, [portable replay](fresh.log) and [original replay](original.log). The [integer check](check.py) reconstructs the 14 residues, enumerates all pairs and carries, and separately tests 17,424 instances of the first identity and 3,300 of the second.
