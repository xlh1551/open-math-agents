# Negative offsets at upper widths

Use [the standing hypotheses](../camellia/README.md) and set \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), and \(s=\lfloor\log_2e\rfloor\). Suppose
\[
 e=pr,\quad p\text{ prime},\quad r\le4p,\quad r+2k=A(p-1)+1,\quad k\ge1 .
\]
Here \(e<2j,\ u=2j-e,\ 2t=u+1,\ g=e+4-4h\).

**Result.** At a failure of \(4h+s\le e+15\), [the two cases](KnautiaUpper.lean) give
\[
 \begin{aligned}
 k<t &\implies u+g\ge s+5+b,\quad u\ge17+b,\quad e\ge2^{33+b},\\
 k\ge t &\implies g+4k\ge s+1+b+u,\quad 4k\ge13+b+u.
 \end{aligned}
\]
In particular \(1\le k\le3\) excludes the second case. The last two columns are **necessary** conditions for any upper failure with \(1\le k\le3\).

| Class | \(\sigma\) | \(c\) | \(b\) | Minimum \(u\) | Minimum \(e\) |
|---|---:|---:|---:|---:|---:|
| \(A\) odd | \(+1\) | 3 | 3 | 20 | \(2^{36}\) |
| \(A\) even, \(p\equiv1\bmod8\) | \(+1\) | 15 | 7 | 24 | \(2^{40}\) |
| \(A\) even, \(p\equiv3\bmod8\) | \(-1\) | 3 | 3 | 20 | \(2^{36}\) |
| \(A\) even, \(p\equiv5\bmod8\) | \(-1\) | 5 | 4 | 21 | \(2^{37}\) |
| \(A\) even, \(p\equiv7\bmod8\) | \(+1\) | 1 | 0 | 17 | \(2^{33}\) |

The \(u\) column states the lower bounds before rounding up to odd integers. There is no assumption that \(r\) is prime.

## Proof

At a failure the [shift identity](KnautiaShift.lean) is \(\lfloor e/2\rfloor+k=\lfloor p/2\rfloor(r+A)\). The [same five sign classes](KnautiaTable.lean) as in [Impatiens](../impatiens/README.md) give
\[
 2^{\lfloor e/2\rfloor+k}\equiv\sigma\pmod{cp},\quad 2^b\le c^2,\quad 2^s<4p^2 .
\]
Write \(B=2^u\), \(q=((2^j-d)^2+B)/d\) and \(2m=u+g\). We have \(q<2^m\) and by [Jonquil](../jonquil/README.md) \(q\ge B+9\).

If \(k<t\), put \(v=t-k\). The [direct candidate](KnautiaShort.lean) \(Q=B+(1-2^v\sigma)^2\) satisfies \(0<Q\le2B+1<2q\) and \(q\equiv Q\bmod8cp\). Jonquil excludes equality. Since \(|q-Q|<q\), we get [\(8cp<q\)](KnautiaLarge.lean). Squaring yields \(s+5+b\le u+g\).

If \(k\ge t\), put \(a=k-t\). [Multiplying out](KnautiaScaled.lean) gives
\[
 4^a q\equiv 4^a B+(2^a-\sigma)^2\bmod cp .
\]
The expression on the right lies strictly between zero and \(4^a q\), so [\(cp<4^a q\)](KnautiaSmall.lean). Squaring gives \(s+1+b+u\le g+4k\). Both conclusions use \(g\le s-12\) and \(u+4\le g\) for the stated consequences. These are restrictions on [possible failures](INDEX.md).

## Verification

Lean 4.33.1 checks seven modules and 13 theorem reports with prebuilt dependencies. For a portable replay extract the complete Xeranthemum base and latest additions together and run `bash ember-next/knautia/verify-all.sh` with [the pinned dependencies](../camellia/README.md). [Independent checks](check.py) cover 50,151 factorizations, 150,453 direct and 100,302 scaled comparisons.
