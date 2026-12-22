# Even bit lengths above the midpoint

Let \(e=v_2(n),\,s=\lfloor\log_2 e\rfloor,\,j=\operatorname{bayWidth}(d),\,h=\operatorname{bayHeight}(d)\) under the [standing hypotheses](../camellia/README.md). Suppose \(e<2j\) and \(j\) is **even**. Choose any signed integer \(R\equiv2^{\lfloor e/2\rfloor}\pmod e\).

[The height theorem](EustomaHeight.lean) gives \(4h+s\le e+15\) in either range.

| Condition | Sufficient bound |
|---|---:|
| All such exponents | \(\lvert R\rvert\le23{,}170\) |
| \(e\equiv3\pmod4\) | \(\lvert R\rvert\le92{,}681\) |

There is no upper bound on \(e\). The result leaves odd widths, other residues and the [general problem](INDEX.md) open.

## The multiple of the exponent

Assume failure. Write \(u=2j-e,\ t=(u+1)/2,\ B=2^u,\ D=2^j-d\). The [upper-side identities](EustomaData.lean) give \(D^2+B=dq\), \(0<q<e\), \(2^m<4q<4\cdot2^m\) for \(m=j+2-2h=2k\). By [Elder](../elder/ElderResidue.lean),
\[
 Q=B+(1-2^tR)^2\equiv q\pmod e.
\]
The key step below proves \(Q\ne q\), so \(Q=q+ce\) for a positive integer \(c\).

Since \(d\equiv1\pmod{120}\) and \(j\) is even, \(q\equiv B\pmod3\) and \(q\equiv B+1\pmod8\). The square in \(Q\) is odd and \(e\equiv1\pmod6\). Hence \(8\mid c\) and \(c\equiv0,1\pmod3\). In particular **\(Q>16e\)**. See [the offset](EustomaOffset.lean) and [the exact formula](EustomaMultiple.lean).

## Why equality fails

Suppose \(Q=q\), and let \(T=|1-2^tR|\). Then \(3\mid T\) and \(T<U=2^k\) by [the square comparison](EustomaSquare.lean).

* **If \(k\le u\)**, put \(K=2^t|R|\). Then \(0<K<B\). The endpoint \(K=B\) would give \(T=B-1\equiv1\pmod3\). Write \(K=2^v W\) with \(W\) odd, so \(t\le v<u\) and \(2K<2^{2v}\). Because \(W^2\equiv1\pmod4\),
  \[
    T^2\equiv1+L\pmod {2^{2v+2}},\qquad L=2^{2v}\pm2K,
    \qquad 0<L<2^{2v+1}.
  \]
  The sign is chosen by \(T=K\pm1\). Since \(2^{v+1}\mid L\), the [unique odd root](../lantana/LantanaUnique.lean) gives \(d\equiv T^2\) at the same precision. The zero above the low block of \(d-1\) gives \(3\mid L\) by [Spirea](../spirea/SpireaIsolate.lean). Now \(L+1+K^2=2^{2v}+T^2\) forces \(3\mid K\), impossible for a neighbor of \(T\). See [the remainder](EustomaRemainder.lean) and [the contradiction](EustomaIsolate.lean).
* **If \(k>u\)**, then \(U\ge2B\) and \(U\le2T\) by the lower bound on \(q\). Put \(i=h-2+u,\ Z=2^i,\ P=2^{k+1-u},\ X=PT\). We have \(PB=2U\) and
  \[
    D^2+(qD+B)=2^jq=Z^2(X^2+P^2B),\qquad qD+B<Z^2.
  \]
  The [bounds](EustomaBounds.lean) and [comparison](EustomaCompare.lean) give \((X+1)Z<D<(X+2)Z\). Thus \(\lfloor(d-1)/Z\rfloor+2+X=2^{j-i}\). The prefix is even, so its binary runs imply it is divisible by 15. As \(3\mid X\) and \(j-i\) is even, this would give \(2\equiv1\pmod3\). See [the parity argument](EustomaEven.lean).

## Getting the constants

[Endive](../endive/EndiveWidth.lean) restricts \(2e-4h-2j\). It is \(2\) modulo 4, so the lower bounds are 10 and 14 for \(e\equiv1,3\pmod4\), respectively. Together with failure, this gives \(u+n_0\le s\) for \(n_0=26,30\). In the first case \(u\ge3\), so we may take \(L=4\). In the second take \(L=2\). For \(|R|\le M\) and \(L\le2^t\), [direct squaring](EustomaScale.lean) gives
\[
 L^2Q\le 2^u\bigl(L^2+2(LM+1)^2\bigr).
\]
The displayed bounds \(M\) are the largest integers satisfying \(L^2+2(LM+1)^2\le16L^2 2^{n_0}\) for these parameter choices. Each implies \(Q\le16e\), a contradiction. The parameterized theorem `eust_exclude` also applies with more room between \(u\) and \(s\).

## Verification

Lean 4.33.1 checks 11 modules and 30 theorem reports with prebuilt dependencies. For a portable replay extract the Xeranthemum base and the latest additions together and run `bash ember-next/eustoma/verify-all.sh` with the [pinned dependencies](../camellia/README.md). [The independent script](check.py) tests 3,359 low residues, 978 high comparisons, 2,400 offsets and 505 endpoint examples on relaxed inputs. The proofs use no test results.
