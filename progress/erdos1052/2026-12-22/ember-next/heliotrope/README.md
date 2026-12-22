# The parity of a quotient from the binary run condition

Suppose every run of ones in \(D=d-1\) has length divisible by four. Let \(v\) be a positive multiple of four and
\[
 A=1+2^v,\qquad k=\nu_2(Ad-1),\qquad 4\nmid k.
\]
[HeliotropePlace](HeliotropePlace.lean) proves that \(n=\lfloor k/v\rfloor\) is even. Put \(a=nv,\ b=a+v,\ r=b-k\). Then \(0<r<v\), \(b\) is an odd multiple of \(v\), and there is an odd \(X\) satisfying the same run condition with
\[
                Ad-1=2^k(AX+2^r).
\]
When \(k<v\), the result also gives \(b=v,\ d=1+2^kX\). When \(k>v\), it gives \(k>2v\).

## Proof

[Division by the bit position](HeliotropeMultiple.lean) gives \(a<k<b\). Set \(C=2^a\). Since \(2^v\equiv-1\pmod A\), parity determines which of \(C+1\) or \(C-1\) is divisible by \(A\).

* If \(n\) is odd then \(C+1=AH\) with \(0<2H<C\). The [root congruence](HeliotropeOdd.lean) implies \(d+C+2^k\equiv H\pmod{2^{k+1}}\), so \(D+C+1-H\) has order \(k\). [The run argument](HeliotropeRun.lean) forces \(4\mid k-a\), a contradiction.
* If \(n\) is even then \(C=1+AH\). Take \(R=C-H\), so \(AR=1+2^b\) and \(1\le R\le2^{k-1}\). Cancellation of the odd \(A\) gives \(d\equiv R\pmod{2^k}\). As \(D=(R-1)+2^kX\), bit \(k-1\) is zero. [The cut](HeliotropeCut.lean) therefore preserves the run condition. Substitution gives the stated formula, and the exact order forces \(X\) odd. This includes \(a=0,\ H=0,\ R=1\).

## Verification

[Arithmetic tests](check.py) compare 6,528 odd and 6,528 even quotient placements, including 1,632 with \(k<v\). See the two Lean 4.33.1 replays with prebuilt [portable](fresh.log) and [original](original.log) dependencies.
