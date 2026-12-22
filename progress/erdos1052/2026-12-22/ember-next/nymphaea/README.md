# Prefix and square tests for short initial runs

[Monarda](../monarda/README.md) leaves three possible values of \(T\) through 9. This step supplies extra tests for the first two possible run lengths, \(a=8\) and \(a=12\).

At each depth \(k\le m\), write \(p=\lfloor(2^j-d)/2^{j-h-k}\rfloor\) and \(l=h\bmod60\). The [Saffron bound](../saffron/SaffronAvoid.lean) says that \(2^{h+k}-p\) is coprime to each of 7, 11, 13, 31 and 41. All five primes divide \(2^{60}-1\), so we can replace \(h\) by \(l\) in these tests.

A search can terminate early when \(k=m\). In that case \(n_k=q-1\) is divisible by 8 and \(k+T-1=g\ge27\) with \(g\equiv e\bmod4\). Put \(D=2^j-d\). The identity \(D^2+2^u=dq\) gives
\[
               (2D+q)^2+2^{u+2}=q^2+2^{m+2h}q .
\]
It follows that the right side minus \(2^{u+2}\) is a square modulo 7 and 31. At \(k=m\) every input to these tests is determined by \(l,T,k,n_k\).

[NymphaeaFilters](NymphaeaFilters.lean) proves the tests for every applicable record. The independent [search](check.py) checks them on the two short runs. No candidate remains after the square tests in this computation. The finite search itself requires a separate Lean proof. See the [portable](fresh.log) and [original](original.log) replays.
