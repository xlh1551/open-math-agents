# Half precision and a finite check for five binary blocks

For any lower [height failure](INDEX.md), let \(u=e-2j,\ g=e+4-4h,\ 2m=u+g\). At \(2w+1=u\), [oxal_half](OxalisHalf.lean) proves
\[
 2^w\mid d+A,\quad A\le2^p \quad\Longrightarrow\quad u\le4p+g.
\]
This covers all \(A\). The [Sweetpea estimate](../sweetpea/SweetpeaWidth.lean) already gives a strict inequality at larger \(w\).

Suppose \(u>4p+g\). Then \(2p+m\le2w\), and \(w\ge3\) since \(w\le2\) would force \(p=0\) and \(A\equiv3\bmod4\). Write \(X=2^w\). From \(dq\equiv1\bmod2^u\) obtain \(Aq+1=aX\). An even \(a\) would give \(2X\mid d+A\) and contradict Sweetpea. Thus \(a\) is odd. Also \(A\equiv7\bmod8\), and \(a\le2^{p+m-w}\) implies \(A\le Aa<X\) by parity.

Read the first two blocks of the [Nasturtium expansion](../nasturtium/README.md). The third begins with
\[
 \left\lfloor(d-1)/X^2\right\rfloor\equiv-1-A(a^2+2A^2)\equiv2\bmod8.
\]
This is the [forbidden word](OxalisForbidden.lean) 010. Only the first two coefficients need to fit in their respective blocks.

## A finite obstruction for more general widths

[OxalisBlocks](OxalisBlocks.lean) obtains five congruences \(Z_i+AF_i\equiv0\bmod2^n\), where \(Z_i=1+\lfloor(d-1)/2^{ni}\rfloor\), if the first four coefficients \(AF_i\) fit. The binary rule applies to each \(Z_i-1\). For \(G=2^k,\ k>0,\ 16G\mid2^n\) and odd \(AF_i\), we have \(Z_i\) odd, \(Z_i\equiv1\bmod15\), and
\[
 y_i=\lfloor Z_i/G\rfloor\bmod240\in\{0,1,3,7,15,30,31,60,61,63,120,121,123,127\}.
\]
[The list](OxalisWindow.lean) follows from the allowed residues modulo 15 after each of five consecutive shifts.

Suppose adjacent coefficients obey \(AF_{i+1}=\sigma AF_i+GJ_i\). Put \(C=0\) for \(\sigma=1\). For \(\sigma=-1\), take \(C=32,16,128,64\) for \(k\equiv0,1,2,3\bmod4\), respectively. [The adjacent remainders](OxalisLinks.lean) below \(G\) agree in the first case and sum to \(G\) in the second. Therefore [the next entry](OxalisMotion.lean) is
\[
 y_{i+1}\equiv
 \begin{cases}
 y_i+15J_i & C=0,\\
 C-1-y_i+15J_i & C\ne0
 \end{cases}
 \pmod{240}.
\]

[The finite test](OxalisTable.lean) starts with \(J_0\bmod16,\ y_0\) and \(B\in\{0,4,8,12,14\}\). It requires odd \(J_0\) unless \(B=14\). For \(C=16\), restrict \(B\) to 0 or 12. For \(C=64\), exclude \(B=14\). Assume \(J_{i+1}\equiv\sigma J_i+\sigma^i B\bmod16\). The counts after successive tests on \(y_1,\ldots,y_4\) are
\[
 2688\ \longrightarrow\ 252\ \longrightarrow\ 49\ \longrightarrow\ 12\ \longrightarrow\ 0.
\]
[oxal_refute](OxalisChain.lean) proves impossibility under these hypotheses. Applying the test to the polynomial coefficients requires a separate proof of the step sizes and the treatment of an exceptional small modulus.

## Verification

Eight Lean 4.33.1 modules give 18 theorem reports, including a kernel computation for the finite test. With the [pinned dependencies](../camellia/README.md), extract the Xeranthemum base and latest additions and run `bash ember-next/oxalis/verify-all.sh`. [Independent checks](check.py) test 2,315 synthetic roots at half precision and enumerate the 2,688 admissible starting cases.
