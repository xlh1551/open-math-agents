# Excluding the upper gaps 24, 26 and 28

[**nem_width**](NemesiaGap.lean) applies under the [restricted five-prime hypotheses](../camellia/README.md). Let \(e=\nu_2(n)\), \(j\) be the bit length of \(d\), and \(h=\operatorname{bayHeight}(d)\). Suppose that \(e<2j\) and \(4h+\lfloor\log_2 e\rfloor>e+15\). Then

\[
 \boxed{\delta=2e-4h-2j\ge30.}
\]

The argument leaves \(\delta=30\) open. The general height estimate and Erdős 1052 also remain open.

## Two finite checks

Put \(t=\delta/2+3\), \(u=2j-e\) and \(m=u+t-1\). [Lavatera](../lavatera/README.md) supplies \(t\ge15\). We rule out \(t=15,16,17\).

1. [Search](NemesiaSearch.lean) starts with all 15 possible values of \(h\bmod60\) congruent to 1 modulo 4. At depth \(k\), track the two quotients
   \[
    p=\left\lfloor(2^j-d)/2^{j-h-k}\right\rfloor,\qquad
    b=\left\lfloor(q-1)/2^{m-k}\right\rfloor.
   \]
   Successive steps append one bit to each. The [walk proof](NemesiaWalk.lean) applies the Camassia tests to every actual prefix, allowing a terminal word at \(k=m\) only when \(k\ge t\). The search forces either \(p=2^k\) at \(k=t+6\), excluded by [Malva](../malva/MalvaBound.lean), or \(b=2048N\) at \(k=t+10\) for a value in the table. All paths have stopped by depth 73.
2. Write \(Y=\lfloor(d-1)/2^u\rfloor\). In the second case, [Zero](NemesiaZero.lean) proves that \(N=\lfloor(q-1)/2^u\rfloor\) and \(\lfloor(d-1)/2^{u-11}\rfloor=2048Y\). The resulting eleven zero bits force \(3,5,11,13\) to divide \(Y\). At each depth \(i\le82\), put \(M=2^i\), \(A=(d-1)\bmod M\) and \(B=Y\bmod M\). We have
   \[
    (A+1)(M+N-B)\equiv1\pmod M.
   \]
   [Node](NemesiaNode.lean) combines this with the digit tests modulo 15 and the conditions \(11,13\nmid M-B\) (each prime separately) and \(11\nmid M-1-A+D\), where \(D=d\bmod11\). The [suffix check](NemesiaSuffix.lean) covers every \(D\) from 0 to 10. No pair survives.

| \(t\) | \(e\bmod4\) | \(N\) | Depth sufficient for all \(D\) |
|---|---|---|---|
| 15 | 3 | 15376 | 82 |
| 16 | 1 | 30752 | 16 |
| 16 | 3 | 25088 | 19 |
| 17 | 1 | 50176 | 36 |
| 17 | 1 | 65041 | 32 |

The [independent check](check.py) uses a modular inverse to compute \(B\) from \(A\) instead of enumerating both suffix bits. The last column records the greatest extinction depth over all eleven residues in that check. The Lean proof uses depth 82 throughout.

[Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
