# Negative offsets at lower widths

Use [the standing hypotheses](../camellia/README.md). Set \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2 e\rfloor\) and \(g=e+4-4h\). As in [Knautia](../knautia/README.md), assume
\[
 e=pr,\qquad p\text{ prime},\qquad r\le4p,\qquad r+2k=A(p-1)+1,\quad k\ge1.
\]
For \(A\) odd put \(b=3\). For \(A\) even and \(p\equiv1,3,5,7\bmod8\) respectively, put \(b=7,3,4,0\).

**Result.** At a lower width \(2j<e\), set \(u=e-2j\). A failure of the height bound requires
\[
 \boxed{\max(2u,u+g)+4k\ge s+1+b.}
\]
For \(1\le k\le3\), [the combined height theorem](LupineResult.lean) proves \(4h+s\le e+15\) under either of the following conditions, using the distance \(u=|e-2j|\) on each side.

* At a lower width, \(2u+4k\le s+b\) and \(u+4k\le12+b\).
* At an upper width, \(u<17+b\) or \(e<2^{33+b}\).

For instance, [lup_twice](LupineResult.lean) treats \(e=p(2p-5)\) throughout \(e-4\le2j\le e+16\). When \(e<2^{33}\), it only requires \(e\le2j+4\). These are conditional results for the [height problem](INDEX.md).

## Why the same constants work for either sign

For a lower failure write \(u=2t+1,\ B=2^u,\ X=4^k,\ W=2^{t+k}\), so \(BX=2W^2\). Put \(2m=u+g\) and \(q=(B(2^j-d)^2+1)/d\). Then \(1<q<2^m<4q\). By [the sign table](LupineTable.lean) we have \(2^{\lfloor e/2\rfloor+k}\equiv\sigma\bmod cp\), where \(\sigma=\pm1,\ 2^b\le c^2\) and \(c\) is odd. [Scale the candidate](LupineScale.lean) to get
\[
 Xq\equiv Q'=X+2(W-\sigma)^2\pmod{cp}.
\]
The left side is zero modulo four, the right side is two modulo four. The difference is a nonzero even multiple of \(cp\), giving [a gap of at least \(2cp\)](LupineParity.lean).

If \(Xq>Q'\), we get \(2cp<Xq<X2^m\). If \(Xq<Q'\) and \(\sigma=1\), we get \(2cp<BX\). Squaring and using \(2^s\le e<4p^2\) proves the bound in both cases.

The remaining case has \(Xq<Q'\), \(\sigma=-1\) and \(c=3\) or \(5\). The earlier [finite result](../jasmine/README.md) gives \(e\ge524599\), hence \(p\ge363\). For \(W\le32\) we would have
\[
 2cp\le Q'-Xq<2\cdot33^2=2178\le2cp .
\]
Thus \(W\ge33\). We get \(Q'-Xq<BX+4W\le35BX/33\) and [\(66cp\le35BX\)](LupineCompare.lean). The [last comparison](LupineJump.lean) uses \(4\cdot35^2\cdot2^b\le(66c)^2\). At \(c=3,b=3\) the margin after dividing by four is just one, since \(8\cdot35^2=9800\) and \(9\cdot33^2=9801\).

## Verification

Lean 4.33.1 checks six modules and 12 theorem reports with prebuilt dependencies. For a portable replay extract the complete Xeranthemum base with the latest additions and run `bash ember-next/lupine/verify-all.sh` with [the pinned dependencies](../camellia/README.md). [Independent checks](check.py) cover 44,984 factorizations, 269,904 synthetic quotient comparisons and 467 instances of the special factorization. The synthetic quotients are only required to satisfy a residue relation.
