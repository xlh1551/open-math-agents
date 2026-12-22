# The first scale of the upper-side remainder

Assume the [two-prefix conditions](../mallow/README.md) for \(x,T\), with \(x+z=N=2^n\) and \(n\) even. [NicotianaScale](NicotianaScale.lean) takes \(k\) as the bit length of \(x\), \(K=2^k\), and \(r=n-k\). Then
\[
 \frac{15K}{16}\le x<K,\quad r\ge5,\quad r\equiv1\bmod4,
 \qquad T+x=N/2+F,\quad 0<F<Q,
\]
where \(Q=2^b=K^2/(2N)\), with both \(k\) and \(b\) odd.

## Endpoints and carries

[The four leading bits](NicotianaHead.lean) force \(16x\ge15K\). The case \(K=N/2\) would give \(N/8\le T<3N/16\) and thus a [forbidden prefix](NicotianaQuarter.lean) of 2. Therefore \(K\le N/4\).

Substituting \(z=N-x\) into the [rounding estimate](../lilac/README.md) gives
\[
    4NF<2x^2<4NF+5N,\qquad F=T+x-N/2 .
\]
Thus \(F\ge-1\). If \(F=0\), the residue of \(T\) modulo 15 is 2 or 8. If \(F=-1\), \(T\) is even with residue 1 or 7. Both violate the prefix rules. [NicotianaRemainder](NicotianaRemainder.lean) proves \(T+x>N/2\) before introducing the natural number \(F\).

Finally \(8F<x\), so the [cut at bit \(k-1\)](NicotianaCut.lean) gives \(\lfloor T/2^{k-1}\rfloor=2^r-2\). This is even and hence divisible by 15, giving \(r\equiv1\bmod4\). Since \(2NF<x^2<K^2\), the power \(Q\) is greater than 1.

## Verification

[Integer tests](check.py) cover 58,163 brackets, including 29,083 at the excluded edge, 41 with zero remainder, 23 with negative remainder and 1,923 positive ones reaching the specified scale. These are local arithmetic checks. See the [portable](fresh.log) and [original](original.log) Lean 4.33.1 replays.
