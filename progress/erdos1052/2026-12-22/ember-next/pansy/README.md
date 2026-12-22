# Square gaps at both endpoints

[The combined theorem](PansyBounds.lean) proves
\[
      (q-W)^2>W,\qquad (4W-q)^2>4W
\]
for any failure of the restricted height bound, at every width. Here \(j\) is the bit length of \(d\), \(u=|e-2j|,\ 2m=e+u+4-4h,\ W=2^{m-2}\), and
\[
 q=\begin{cases}
  (2^u(2^j-d)^2+1)/d & 2j\le e,\\
  ((2^j-d)^2+2^u)/d & e<2j.
 \end{cases}
\]
See [the exact scope](INDEX.md), [Kunzea](../kunzea/README.md) for the lower side and [Waterlily](../waterlily/README.md) for the endpoint \(4W\).

## How the upper side closes

Assume \(e<2j\) and \((q-W)^2\le W\). [Mallow](../mallow/README.md) gives two words \(x,T\) whose prefixes have restricted residues. [Nicotiana](../nicotiana/README.md) and [Ostara](../ostara/README.md) give \(K=2^k,\ Q=2^b,\ J=2^\ell,\ a=k-\ell,\ G=QJ/K=2^{b-a}\), with \(b\ge a+3\). We have
\[
   15K\le16x<16K,\qquad 11J<16y<16J,\qquad
   4Qy(K+x)<4K^2E<4Qy(K+x)+5K^2 .
\]
[Comparison](PansyEstimate.lean) gives \(5G<4E\) and \(E\le2G+1\). If \(E=2G+1\), then \(T+E\equiv10\bmod15\), together with \(4\mid a\) and odd \(b\), would force \(T\bmod15\) to be 5 or 8. Both are forbidden.

Thus \(5S<E\le8S\) at \(S=G/4\). The identity \(x+T+E=N/2+Q\) has right side divisible by \(S\) with quotient 80 modulo 240. [The final cut](PansyExit.lean) puts \(\lfloor x/S\rfloor+\lfloor T/S\rfloor\) in 71 through 74 modulo 240. [Lilac](../lilac/README.md) excludes all four residues by checking 196 pairs. Strictness at \(5S\) is essential because 75 is attainable.

## Verification

[Arithmetic tests](check.py) cover 2,904 synthetic second-scale cases, including eight excluded upper endpoints and 619 final carries. The [portable](fresh.log) and [original](original.log) Lean replays use prebuilt dependencies. The interior between the two gaps still needs a separate argument.
