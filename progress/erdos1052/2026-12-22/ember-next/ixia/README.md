# Excluding equal exponents in the root congruence

Take the [Fuchsia data](../fuchsia/README.md) for a gap \(z=q-W\) with \(z^2\le W\), on the side \(e=2j+u\). Put
\[
 A=1+2^v,\quad z=A+2^L s,\quad s=1+2^i f,\quad
 \delta=Ad-1,\quad W=2^w .
\]
[IxiaEqual](IxiaEqual.lean) proves \(u\ne L\). In particular the two corrections in [the basic congruence](IxiaData.lean)
\[
               \delta\equiv 2^u d^2-2^Lsd\pmod W
\]
have distinct orders. Thus \(k=\nu_2(\delta)=\min(u,L)\), and [Heliotrope](../heliotrope/README.md) applies since both exponents are odd.

## Resolving the possible cancellation

For \(u=L\), [IxiaOrder](IxiaOrder.lean) replaces the congruence by
\[
 (A-2^Ld)\delta\equiv-2^Ld(2^i f+2^v s)\pmod W.
\]
The first factor is odd and \(i\ne v\) by their residues. Hence \(k=L+\min(i,v)\), which is 1 or 2 modulo 4. Heliotrope gives an odd legal word \(X\), with \(0<r<v\) and \(4\mid k+r\), such that \(\delta=2^k(AX+2^r)\).

Since \(2(L+i)<w\), at least \(v\) bits remain after division by \(2^k\). [IxiaBalance](IxiaBalance.lean) uses \(d\equiv1\bmod 2^v\) to give
\[
 X+2^r\equiv-(2^{i-p} f+2^{v-p}s)\pmod{2^v},
 \qquad p=\min(i,v).
\]
* For \(i<v\), the order of \(X+f\) is \(\min(v-i,r)\), which is 3 or 2 modulo 4. This contradicts the [two-word rule](../galanthus/README.md) applied at position \(L+i\).
* For \(i>v\), \(s\equiv1\bmod 2^v\). The order of \(X+1\) is \(\min(i-v,r)\), which is 1 or 3 modulo 4. The run condition requires divisibility by four.

## Verification

[Integer tests](check.py) lift 31,470 synthetic odd roots, including 858 with equal exponents. Of those, 177 have an even quotient and \(i<v\), and 261 have an even quotient and \(i>v\). The tests concern valuations and precision. See also the Lean 4.33.1 replays with prebuilt [portable](fresh.log) and [original](original.log) dependencies.
