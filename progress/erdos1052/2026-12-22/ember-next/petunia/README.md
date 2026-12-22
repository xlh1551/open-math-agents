# The negative bound for all magnitudes

For a lower failure in the [height problem](INDEX.md), take \(u=e-2j,\ g=e+4-4h,\ 2m=u+g\). Let \(2w<u\), \(A\le 2^p\) and \(2^w\mid d+A\). Then [pet_bound](PetuniaResult.lean) gives
\[
 4w\le4p+3m,\qquad\text{or equivalently}\qquad u\le8p+3g+4(u-2w).
\]
If \(3w>3p+2m\), [pet_round](PetuniaResult.lean) also gives
\[
 15\mid A,\qquad16\lceil w/4\rceil\le4p+3m,\qquad8\lceil w/4\rceil+3\le u.
\]
At \(2w+1=u\) the [half-precision result](../oxalis/OxalisHalf.lean) gives the stronger \(u\le4p+g\).

## Reading the five coefficients

Assume \(4w>4p+3m\), which implies \(3w>3p+2m\). Take the [Nasturtium data](../nasturtium/README.md) with \(a2^n=Aq+1\), \(a\) odd, \(n\ge w\), \(t=u-2n\) and \(c=2^tA^2\). Then \(A\equiv7\bmod8\) and \(n\ge\max(7,t+3)\). The [five blocks](../oxalis/OxalisBlocks.lean) have \(Z_i=1+\lfloor(d-1)/2^{ni}\rfloor\) satisfying \(Z_i+AF_i\equiv0\bmod2^n\), with
\[
 F_i=1,\ a,\ a^2+c,\ a^3+3ac,\ a^4+6a^2c+2c^2
\]
in order. The case \(t=1\) forces the forbidden low bits 010 in the third block, so \(t\ge3\).

[Choose](PetuniaChoose.lean) \(\sigma=\pm1\) according to \(a\bmod4\) and \(a=\sigma+Gz,\ G=2^k\), where \(2\le k<t\) and \(z\) is odd unless \(k=t-1\). This ensures \(16G\mid2^n\).

## The small exception

If \(t=3\) and \(z\) is odd, then \(a\equiv3,5\bmod8\). The first gives \(Aa\equiv5\bmod8\), again forcing 010. For the second, \(Aa\equiv3\bmod8\). Applying the binary rule at a shift of two in the second block and three in the first and third gives
\[
 Aa\equiv3\bmod64,\qquad A,\ AF_2\bmod128\in\{7,15,31,63,127\}.
\]
But \(A(AF_2)=(Aa)^2+8A^4\equiv17\bmod128\). [None of the 25 products](PetuniaSmall.lean) has that remainder.

## The general step

Write \(R=c/G\), \(B=A(Gz^2+R)\) and [take](PetuniaPairs.lean)
\[
 (J_0,J_1,J_2,J_3)=A\big(z,\ za+R,\ z(a^2+c)+2aR,\ z(a^3+3ac)+R(3a^2+2c)\big).
\]
Then \(AF_{i+1}=\sigma AF_i+GJ_i\). [The three differences](PetuniaDiff.lean) are
\[
\begin{aligned}
 J_1-\sigma J_0&=B,\\
 J_2-\sigma J_1&=\sigma B + A(G^2z^3+3zc),\\
 J_3-\sigma J_2&=B + A(Gz^2(a^2-1)+6azc+2Rc).
\end{aligned}
\]
Outside the exception, \(16\mid zc\), \(16\mid G^2\) and \(16\mid2Rc\). Since \(a\) is odd, [the extra terms vanish modulo 16](PetuniaErrors.lean).

If \(k=t-1\), then \(B\equiv14\bmod16\). Otherwise \(B\) is a multiple of four and \(J_0\) is odd. For the negative sign and \(k\equiv1\bmod4\), \(k\ge5\) and \(t-k\) is even, so \(B\equiv0,12\bmod16\). For \(k\equiv3\bmod4\), \(k\ne t-1\). These [residue restrictions](PetuniaBase.lean) supply [the phase rows](PetuniaRow.lean). The [step sizes](PetuniaRates.lean) now meet all hypotheses of the [Oxalis finite test](../oxalis/README.md), which [excludes the five blocks](PetuniaExclusion.lean).

Under the weaker hypothesis \(3w>3p+2m\), one still has \(4\mid n\) and \(t\ge3\). Apply the proved bound at \(n\) in place of \(w\) and use \(n\ge4\lceil w/4\rceil\).

## Verification

Ten Lean 4.33.1 modules give 24 theorem reports. For portable replay extract the Xeranthemum base and latest additions and run `bash ember-next/petunia/verify-all.sh` with [the pinned dependencies](../camellia/README.md). [Independent checks](check.py) compare 43,008 regular coefficient tuples across all five phase classes and 2,048 exceptional tuples. They reconstruct the residues directly by the Chinese remainder theorem.
