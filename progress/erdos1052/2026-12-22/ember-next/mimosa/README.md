# A bound for every small positive remainder

Work under the standing [height hypotheses](INDEX.md). Suppose a lower failure has width \(j\), height \(h\), \(u=e-2j>0\) and \(g=e+4-4h\). If \(0<A\le2^p\) and \(d\equiv A\bmod 2^w\), [MimosaPositive](MimosaPositive.lean) proves
\[
 u\le 6p+2g+1\quad\text{or}\quad 4w<u+g+4p.
\]
For \(w\le u\) it also proves \(\min(3w,u+w)\le3p+u+g+1\). The alternative follows by applying this result at \(w'=\lfloor(u+1)/2\rfloor\) after [the extension lemma](../dogwood/DogwoodExtend.lean) when \(4w\ge u+g+4p\) and \(u>6p+2g+1\).

These bounds also hold for \(Aq\equiv1\bmod2^w\), \(w\le u\), since [\(qd\equiv1\bmod2^u\)](MimosaInverse.lean). For [prime exponents](MimosaPrime.lean) the same conclusions hold whenever \(w\le\lfloor(u+3)/2\rfloor\) and
\[
 1+Aek\equiv3A\bmod 2^w,
\]
with \(k\) the multiplier in the [prime equation](../ginger/GingerData.lean). The two signs there have the same reduction at this precision. Existence of such a small \(A\) is a separate question.

## The lift and the obstruction

Write \(B=2^u,\ 2m=u+g,\ X=2^w,\ z=Aq-1\). Then \(X\mid z\). Set \(F=A(1-z+z^2+BA^2)\). The [polynomial identity](MimosaIdentity.lean)
\[
 Fq=1+z^3+B(A^2+zA^2)
\]
and \(dq\equiv1+Bd^2\bmod 2^j\) give [\(d\equiv F\bmod 2^\ell\)](MimosaLift.lean) for \(\ell=\min(3w,u+w)\), since \(q\) is odd, \(j\ge3u\), and \(X\mid d-A\).

If \(\ell\ge3p+2m+2\), then \(2A<2^w\) and [\(2F\le2A^3(q^2+B)<2^\ell\)](MimosaBound.lean). The binary restriction on \(d-1\) therefore gives \(A\equiv F\equiv1\bmod15\) by separation at a zero bit. Reducing the formula for \(F\) modulo three and using odd \(u\) gives \(z^2-z-1\equiv0\bmod3\), which has no solution.

## Verification

Six local Lean 4.33.1 modules give 12 theorem reports. After extracting the Xeranthemum base and latest additions, run `bash ember-next/mimosa/verify-all.sh` with the [pinned dependencies](../camellia/README.md). [Independent arithmetic checks](check.py) compare 110,848 synthetic modular roots, including 8,136 cases with \(A\equiv1\bmod15\), and 138,880 reductions of the two signed equations. These tests do not construct height failures.
