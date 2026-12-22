# The leading digits of an isolated residue

In the lower case of [Tulip](../tulip/README.md), use \(j\) for the width, \(h\) for the height, \(u=e-2j\), \(g=e+4-4h\), \(2m=u+g\) and \(D=2^j-d\). Suppose \(u<2w\le2u\), \(d\equiv\pm A\pmod{2^w}\), \(0<A\le2^p\) and \(4p+g\le u\).

[UrsiniaWidth.lean](UrsiniaWidth.lean) proves that every such failure has
\[
g\ge7,\qquad 2D<3\cdot2^{j-h}.
\]
For the smallest \(k\) with \(A\le2^k\), it also gives
\[
7\le k\le p,\quad k\equiv0\pmod2,\quad
121\cdot2^k<128A,\quad 4k+g+6\le u.
\]
The strict lower bound on \(A\) certifies minimality of \(k\). The conclusion is conditional on the short residue.

## The gap modulo 11

Only the positive sign survives. We have \(A>1\), \(A\equiv1\pmod{120}\) and \(d=A+2^nX\) with \(n\ge2p+2\). Thus \(A\ge121,\ k\ge7\). Write \(d-1=A-1+2^k B\). Then \(2^9\mid B\). [Saffron](../saffron/README.md) rules out any multiple of 11 among the values \(\lfloor(d-1)/2^i\rfloor+1\). At \(i=k,\ldots,k+9\), this forbids \(B\equiv-2^{i-k}\pmod{11}\). The ten forbidden residues exhaust all nonzero classes, so \(11\mid B\).

Both \(B\) and \(d-1\) are legal words. The top four bits of \(A-1\) must be ones. Indeed, dropping all lower bits gives \(16B\) plus an integer from 8 to 15, and [Nerine](../nerine/README.md) allows only residues \(0,1,3,7\) modulo 15. Since \(15\mid B\), the only choice is 15. If \(128A\le121\cdot2^k\), the leading seven bits of \(A-1\) then spell 120. Shifting by \(k-7\) and adding one gives \(128B+121\), a multiple of 11. This proves the strict inequality.

## The run below bit \(u\)

[Tamarisk](../tamarisk/README.md) gives \(d+L=2^uY\) with \(Y\) odd and \(L=A^2q-2A\). Set \(a=m+2k\), which is even because \(j\equiv1\pmod4\) and \(u\) is odd. The bounds \(2^{m-2}<q<2^m\) and the new lower bound on \(A\) give
\[
2^a\le8L,\quad L<2^a,\quad
2L<2^a\ \Longrightarrow\ 16q<9\cdot2^m.
\]
The last implication uses \(9\cdot121^2-8\cdot128^2=697\) and \(2^{m+k}\ge1024\) to absorb the subtraction of \(2A\).

If \(L\) has bit length \(i+1\), the ones just below bit \(u\) of \(d-1\) form a run of length \(u-(i+1)\). This follows by complementing \(L\) in the bottom \(u\) bits. The length must be divisible by four. Among the possible bit lengths \(a-2,a-1,a\), only \(a-1\) works. Therefore \(2L<2^a\), \(a+3\le u\) and \(u-a+1\equiv0\pmod4\). The last congruence and odd \(h\) force even \(k\).

By [UrsiniaPosition.lean](UrsiniaPosition.lean), \(16q<9\cdot2^m\). Applying \(dq=1+2^uD^2\) and \(d<2^j\) gives the deficit bound. This contradicts [Fern](../fern/README.md) if \(g=3\). [Gardenia](../gardenia/README.md) excludes \(g=5\) and gives \(g\ge3\). Since \(g\) is odd, \(g\ge7\).

## Verification

The ten modules have eleven Lean theorem reports. Replays use prebuilt dependencies. The independent check.py tests the small modulus, leading digits, run lengths and numerical inequalities. See the [guide](INDEX.md) for the other results.
