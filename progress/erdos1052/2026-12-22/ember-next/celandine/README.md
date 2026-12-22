# Both endpoint bounds for every width

[CelandineBounds](CelandineBounds.lean) proves a necessary condition for any failure of the height estimate \(4h+\lfloor\log_2 e\rfloor\le e+15\) under the restricted five-prime and zero odd cost hypotheses [specified here](../camellia/README.md). Put \(j=\mathrm{bayWidth}(d),\ h=\mathrm{bayHeight}(d),\ u=|e-2j|,\ 2m=e+u+4-4h,\ W=2^{m-2}\) and \(A=2^j-d\). Define
\[
q=
\begin{cases}
 (2^u A^2+1)/d & 2j\le e,\\
 (A^2+2^u)/d & e<2j.
\end{cases}
\]
Then
\[
            \boxed{(q-W)^3>2W \qquad (4W-q)^2>4W.}
\]
In particular the quotient stays more than a cube root of \(2W\) above the lower endpoint and more than a square root of \(4W\) below the upper endpoint. This excludes two ranges of possible quotients. It leaves the middle range open.

## How the upper case closes

[Waterlily](../waterlily/README.md) proved the square bound and [Xylosma](../xylosma/README.md) proved the cubic bound when \(2j\le e\). Suppose \(e<2j\) and \(z=q-W\) satisfies \(z^3\le2W\). [Yam](../yam/README.md) rules out \(z=1\). Write \(w=m-2\).

[Aconite](../aconite/README.md) gives \(z=1+Vt,\ V=2^v,\ t\) odd, with \(v\ge4,\ 4\mid v\). It bounds \(u\) by the bit length \(n\) of \(z\) and proves \(3n\le w+3\). The legal words \(D=d-1,\ Y=2W(2^h-1)-z,\ P=4WY+z^2-1\) have all maximal runs of ones of length divisible by four.

[Borage](../borage/README.md) uses the first [Zizia](../zizia/README.md) test to leave only \(u=2v-1\) and \(t+1=U+Va\), where \(U=V/2\). Hence \(w\ge4v\).

1. If \(U\nmid a\), write \(a=2^i c\) with \(i<v-1\) and \(c\) odd. From \(X=D/V\) and \(X+U\equiv t\bmod 2^u\), [CelandineLower](CelandineLower.lean) obtains a run of \(v+i\) ones. But \(Y+2^u(1+2a)\equiv V-1\bmod W\). Since \(V-1<2^{u-1}\), the quotient after dropping \(u\) bits from \(Y\) starts just above a zero. [CelandineUpper](CelandineUpper.lean) proves its trailing run has length \(i+1\). Both lengths must be divisible by four, impossible since \(4\mid v\).
2. Thus \(t+1=U+2U^2b\), including the case \(a=0\). Set \(S=P/(2V),\ T=\lfloor Y/V\rfloor,\ G=U^3/4,\ J=1+2U^2-U\). The legal word \(S\) is a multiple of 15. [CelandineForm](CelandineForm.lean) proves \(15\mid T\) from \(Y+1=V(T+1)\). The precision \(w\ge4v\) gives
\[
             S+T+1\equiv Ut^2\equiv U(U-1)^2\pmod {16G}.
\]
3. [CelandineConflict](CelandineConflict.lean) applies the second [Zizia exclusion](../zizia/ZiziaLastCut.lean). The quotient \((S+T+J)/G\) is 4 modulo 16 and 2 modulo 15. The two prefixes at scale \(G\) and their carry cannot produce those residues.

## Checks

Local Lean 4.33.1 with prebuilt dependencies, [portable replay](fresh.log), [original replay](original.log) and [module list](modules.txt). The independent [integer check](check.py) verifies 10,221 conflicts of run lengths and 1,216 final carry identities. These tests cover examples of the formulas. The theorem has no finite upper cutoff.
