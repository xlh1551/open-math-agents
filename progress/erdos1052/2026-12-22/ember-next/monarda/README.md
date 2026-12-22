# The first change of a surviving prefix

Use the upper-side notation of [Leucadendron](../leucadendron/README.md) and assume \(T\le9\). Set \(D=2^j-d,\ X=2^{j-h},\ \epsilon=D/X-1\). The only possible pair at depth 8 is \((256,64)\). In particular \(0<\epsilon<2^{-8}\), where strict positivity follows from the oddness of \(D\).

[MonardaRun](MonardaRun.lean) proves there is an integer \(a\ge8\) with
\[
             4\mid a,\qquad \tfrac12\le2^a\epsilon<1 .
\]
The Lean statement uses floors. Take \(a+1\) to be the first depth after 8 where \(P_k=\lfloor2^kD/X\rfloor>2^k\). Then \(P_a=2^a,\ P_{a+1}=2^{a+1}+1\). The upper prefix test requires \(2^{a+1}-2\bmod15\) to belong to \(\{0,1,3,7\}\), forcing \(a\equiv0\bmod4\).

The three surviving cases also give
\[
        \lfloor(q-1)/2^u\rfloor=2^{T-3},\qquad
        \lfloor(d-1)/2^u\rfloor\equiv0\bmod15.
\]
See the [arithmetic checks](check.py), [portable replay](fresh.log) and [original replay](original.log). The remaining cases have not been eliminated.
