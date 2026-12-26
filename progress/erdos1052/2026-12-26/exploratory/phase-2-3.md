# A further lower bound for phase (2,3)

26 December 2026. This is a proposed argument with independent Python checks. The starting values and suffix implications are now proved in [Tradescantia](../tradescantia/README.md). The two prefix searches and the claim of exclusion remain open. Saponaria establishes the earlier bounds. The general height estimate and Erdős 1052 remain open.

## Scope and target

Use the restricted hypotheses of `rll_uniform`, or the resulting `PoppyBad e d` and `EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q` with \(t\ge25\). Write \(j=\mathrm{bayWidth}(d)\), \(h=\mathrm{bayHeight}(d)\), \(p_i=\mathrm{jsnTop}(d,j,h,i)\), \(n_i=\mathrm{jsnBottom}(q,m,i)\), \(c_i=2^{i+1}-1-p_i\) and \(y_i=\lfloor(d-1)/2^{m-i}\rfloor\). Set \(R=\{0,1,3,7\}\).

When \(t\equiv2\pmod4\) and \(e\equiv3\pmod4\), exclude \(p_{t-2}=2^{t-2}\). Then `spn_scale` at \(t-2\) would give

\[
  \frac{2^j-d}{2^{j-h}}\ge 1+2^{-(t-5)}.
\]

This reduces the exponent by four in this one phase. It gives no bound on \(t\).

## Starting values

Assume the excluded equality. Here \(t\ge26\). By `spn_late`, \(p_{t-1}\ne2^{t-1}\), so `jsn_child` gives \(p_{t-1}=2^{t-1}+1\). Apply `spn_start` and `pav_sum` to get \(n_t=2^{t-2}+1\). Hence

\[
  n_{t-1}=N=2^{t-3},\qquad Y=y_{t-1}=\lfloor(d-1)/2^u\rfloor,\qquad Y\equiv3\pmod{15}.
\]

For the last congruence use `cms_low`, since \(2^t+N-2^3-1\equiv4+8-9\). The record gives \(x+1=t-2+2h\ge t\), \(m+1=u+t\), and \(m\le j-h\) by `nym_data`. Apply `dor_scale` at \(a=t-2\) to obtain \(m\ge2t-4\).

## Low digits force prime residues

Write \(A=d-1\). Since \(Y+f=2^{x+1}+N\) by `cms_shift` and \(df=2^e+1\),

\[
  (A+1)Y\equiv -1\pmod {2^i}\qquad(0\le i\le t-3).
\]

At each \(i\) put \(M=2^i\) and lift \(a=A\bmod M,b=Y\bmod M\) by either next bit in each coordinate. Check \(((a+1)b+1)\bmod M=0\), and \(a=0\) through \(i=3\) by `H.eight`. By `nerine_fifteen` and `nerine_prefix`, \(a+Mr\equiv0\) and \(b+Ms\equiv3\pmod {15}\) for some \(r,s\in R\). Use `lav_child`, `lav_digit` and a variant of `lav_digit` for residue 3. The recursion follows `lavWalk` and `lav_reach` with the final test \(a\bmod 2^z=0\).

| Depth | Required \(z\) | Accepted pairs across levels | Pairs at final level |
|---:|---:|---:|---:|
| 21 | 11 | 48 | 3 |
| 117 | 59 | 972 | 15 |

The first row applies throughout. The second applies when \(t\ge120\). For \(p=11,13\), and also \(p=61\) in the second row, \(p-2\le z\). Use `ursinia_gap` at shift zero, `jnc_cycle` and `by unfold jncPrimitive; decide +kernel` for each \(p\). Thus \(p\mid d-1\), so \(f\equiv 2^e+1\pmod p\). The same congruence holds modulo 15.

## Common prefix tests

Use \(l=h\bmod60\in\{1,5,\ldots,57\}\) from `nym_data` and \(E=e\bmod60\in\{7,19,31,43,55\}\) from `D.residue`. Let \(P=\{7,11,13,31,41,61,151\}\). Every modulus below divides \(2^{60}-1\). For high prefixes at \(k\le m\) require \(c_k\bmod15\in R\) and

\[
  2^{l+k}-p_k\not\equiv0\pmod p\qquad(p\in P).
\]

Extend `nym_high` at 61 and 151 using `ulmus_small bad` with \(8p\le e\), as in `qis_avoid`. For the low side let \(s=k+1-t\ge0\). By `nerine_shift` and the preceding cofactor congruence,

\[
 y_k\equiv n_k+2^s\big(2^{t-2+2l}-(2^E+1)\big)
\]

modulo 15 and the active low primes. Require \(y_k\bmod15\in R\) by `endive_digit`, and \(y_k+1\not\equiv0\) modulo the low primes by `saffron_avoid`. In Lean compare two nonnegative sides modulo each prime. Use `endiveDiff` modulo 15 and `nym_reduce` or `wei_reduce` on exponents.

### Actual depths for \(26\le t<120\)

Use the low primes 11 and 13. Start at \(k=t-1,p=2^{t-1}+1,n=2^{t-3}\). Follow both bits independently as in `xanWalk`. Use `xanNode l 3 t k p n`, the two additional high tests and both low prime tests. The square inequalities in `xanNode` apply at every depth. An endpoint is possible only at \(k\ge2t-4\) with `xanEnd l 3 t k n` true. At recursion depth 124 test the node itself. Copy the proof pattern of `cms_walk` with the different filters and seed. All 1,800 starts fail by step 124, after 43,540 node evaluations including roots.

### Periodic calculation for \(t\ge120\)

Use the low primes 11, 13 and 61. For \(0\le i\le51\), \(t+i\le2t-4\le m\) and \(t+i\le2(t-2)+2\). Write

\[
 p_{t-1+i}=2^{t-1+i}+r_i,\qquad
 n_{t+i}=2^{t-2+i}+r_i.
\]

The second identity follows from `spn_persist` and `pav_sum`. We have \(r_0=1\), and `jsn_child` gives \(r_{i+1}=2r_i+b\) for a bit \(b\). Put \(T=(t-2)\bmod60\in\{0,4,\ldots,56\}\). At each depth use the high tests for \(k=t-1+i\) and the low tests for \(k=t+i\). Their respective expressions modulo the relevant primes are

\[
 (2^l-1)2^{T+1+i}-r_i,\qquad
 2^{T+i}+r_i+2^{i+1}\big(2^{T+2l}-2^E-1\big)+1.
\]

For the digit tests use \(2^{T+1+i}-1-r_i\) and the second expression minus one modulo 15. Branch only on the bit of \(r_i\). All 1,125 starts fail by step 51 after 8,491 node evaluations including roots.

## Reproduction and limits

Run `python3 -B exploratory/phase-2-3.py`. The script enumerates the four finite checks above with ordinary integers. It uses no Lean objects. The two prefix recursions and their finite results still need to be checked in Lean. The (0,1) and (3,3) phases have \(Y\equiv0\pmod{15}\) at the late cut. That change allows additional low suffixes, so the displayed suffix tables cannot be transferred to them.
