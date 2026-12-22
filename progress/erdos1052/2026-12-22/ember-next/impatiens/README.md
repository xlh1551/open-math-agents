# Composite exponents near a multiple of a prime

Under [the standing hypotheses](../camellia/README.md) put \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(u=|e-2j|\), \(g=e+4-4h\), and \(s=\lfloor\log_2e\rfloor\). Suppose
\[
 e=pr,\quad p\text{ prime},\qquad r=A(p-1)+2k+1\le4p,\qquad A\ge0,\quad k\ge1.
\]
The cofactor \(r\) may be composite. Let
\[
 L=\max(2u,4k+2,u+g),\qquad U=2g+4k.
\]

**Result.** A failure of \(4h+s\le e+15\) must satisfy
\[
 2j<e\ \Longrightarrow\ L\ge s+4,\qquad
 2j>e\ \Longrightarrow\ U\ge s+10 .
\]
[The uniform theorem and its contrapositive](ImpatiensHeight.lean) follow from [the sharper table](ImpatiensTable.lean). The two rightmost columns apply separately according to the width.

| Condition | \(R\) | \(c\) | Lower \(L\) at least | Upper \(U\) at least |
|---|---:|---:|---:|---:|
| \(A\) odd | \(2^k\) | 3 | \(s+8\) | \(s+13\) |
| \(A\) even, \(p\equiv1\bmod8\) | \(2^k\) | 15 | \(s+12\) | \(s+18\) |
| \(A\) even, \(p\equiv3\bmod8\) | \(-2^k\) | 3 | \(s+4\) | \(s+12\) |
| \(A\) even, \(p\equiv5\bmod8\) | \(-2^k\) | 5 | \(s+5\) | \(s+14\) |
| \(A\) even, \(p\equiv7\bmod8\) | \(2^k\) | 1 | \(s+5\) | \(s+10\) |

For example, when \(e=p(2p+5)\), [the theorem imp_twice](ImpatiensHeight.lean) proves the height estimate at lower widths with \(u\le15\) and \(2u\le s+3\). Here \(A=2,k=3\). The second restriction is automatic for \(s\ge27\). This family permits an unbounded difference between \(r\) and \(p\).

## Why the sign depends on both factors

At a failure, \(p,r\) are odd and \(e\ge65536\), so \(p>15\). By [the exponent identity](ImpatiensShift.lean)
\[
 \lfloor e/2\rfloor=\lfloor p/2\rfloor(r+A)+k .
\]
Euler's criterion gives the sign of \(2^{\lfloor p/2\rfloor}\) modulo \(p\). The power \(r+A\) is even precisely for odd \(A\). For instance \(p=2011,\ r=4027\) has \(A=2,k=3\) and gives residue \(-8\) modulo \(3p\). This illustrates only the arithmetic of the sign.

[The short cycles](ImpatiensCycle.lean) show that the sign agrees modulo \(c\) as chosen in the table. Hence by [the Chinese remainder theorem](ImpatiensCrt.lean) we have \(2^{\lfloor e/2\rfloor}\equiv R\bmod cp\). Since \(120e\mid d-1\), the [lower](ImpatiensLower.lean) and [upper](ImpatiensUpper.lean) congruences give \(q\equiv Q\bmod cp\) for the actual quotient and candidate defined in [Hawthorn](../hawthorn/README.md). Both are \(1+2^u\bmod8\) because \(R\) is even. Hawthorn excludes equality. Thus [the two positive integers differ](ImpatiensCandidates.lean) by a nonzero multiple of \(8cp\), giving \(q>8cp\) or \(Q>8cp\).

## Converting the gap to a width bound

If \(q>8cp\), then \((8cp)^2<q^2<2^{u+g}\). Otherwise use
\[
 Q_{\rm lower}-1\le F\,2^{\max(u,2k+1)},\qquad
 8Q_{\rm upper}\le G\,2^{u+2k}.
\]
The constants are \((F,G)=(1,18)\) for \(R=2^k\) and \((4,27)\) for \(R=-2^k\). See [the lower estimate](ImpatiensEstimate.lean) and [the upper estimate](ImpatiensTop.lean). The strict comparison \(2^s\le e<4p^2\) now suffices. In particular if \(ap\le b2^v\) with \(b>0\) and \(4b^2 2^i\le a^2\), then [squaring](ImpatiensJump.lean) gives \(s+i+1\le2v\). The [transfer lemma](ImpatiensTransfer.lean) also uses \(g\ge u+4\) above the central width.

## Verification

The 14 Lean modules have 27 theorem reports. The two local replays use Lean 4.33.1 and prebuilt dependencies. For a portable replay extract the complete Xeranthemum base with the latest additions and run `bash ember-next/impatiens/verify-all.sh` with [the pinned dependencies](../camellia/README.md). Independent [arithmetic tests](check.py) check 42,144 factorizations and 10,240 pairs of estimates. The [general height inequality](INDEX.md) and the prime-exponent case remain open.
