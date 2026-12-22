# Excluding signed powers of two at every width

Use [the standing hypotheses](../camellia/README.md) and suppose the height estimate fails. Write \(e=v_2(n_0)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(D=2^j-d\), \(g=e+4-4h\), \(u=|e-2j|\), \(2m=u+g\), \(B=2^u\). The exponent \(u\) is odd. For an integer \(R\) define the candidate quotient \(Q\) by the following table.

| Width | Time | Actual \(q\) | Candidate \(Q\) |
|---|---|---|---|
| \(2j<e\) | \(u=2t+1\) | \((BD^2+1)/d\) | \(1+2(2^t-R)^2\) |
| \(2j>e\) | \(2t=u+1\) | \((D^2+B)/d\) | \(B+(1-2^tR)^2\) |

**Result.** If \(|R|=2^k\) for any integer \(k\ge0\), then \(q\ne Q\) in [the lower case](HawthornPower.lean) and [the upper case](HawthornElder.lean). The proof needs no congruence hypothesis on \(R\). In particular it also applies when \(R\) represents \(2^{\lfloor e/2\rfloor}\) modulo just one factor of \(e\).

More generally, assume
\[
 a\ge8,\qquad 31\cdot2^a\le32|R|\le33\cdot2^a .
\]
Then [the upper exclusion](HawthornUpper.lean) still holds. [The lower exclusion](HawthornNear.lean) holds if also \(2^k\mid R\) for some \(k\ge8\) with \(2k\ge a+5\). This covers the powers with \(a=k\ge8\). For smaller powers we apply the existing finite proofs of [Elder](../elder/ElderFinite.lean) and [Freesia](../freesia/FreesiaFinite.lean) to the actual quotient. In the upper case both constructions of \(q\) agree by cancellation modulo \(2^j\), since they are smaller than \(e<2^j\).

## The forbidden interval

At either width \(q<2^m<4q\). For \(b>0\) of parity opposite to \(m\), the bounds
\[
 3\cdot2^b+4\le4q,\qquad 8q\le9\cdot2^b
\]
force \(b\le m\le b+2\), hence \(m=b+1\). [This contradicts](HawthornMiddle.lean) the interval restriction in [Lantana](../lantana/LantanaBand.lean).

Suppose \(q=Q\). At an upper width [Eustoma](../eustoma/EustomaEven.lean) forces \(j\) odd, so \(m\) is odd. With \(W=2^{t+a}\) and \(T=|1-2^tR|\) we have \(61W\le64T\le67W\) and \(128B\le W^2\). Thus \(q=B+T^2\) is in the forbidden interval for \(b=2(t+a)\).

At a lower width [Bellflower](../bellflower/BellflowerMiddle.lean) forces odd \(j\), so \(m\) is even. The [size argument](HawthornLower.lean) gives \(2^t<18|R|\) and \(q<723R^2\). The identity
\[
 q-B-1=2R(R-2^{t+1})
\]
gives divisibility by \(2^w\) for \(w=k+1+\min(k,t+1)\). [Gladiolus transfers the bound](HawthornOrder.lean) to \(w+\min(w,u)<m\). This works even for \(w>j\) by first transferring at precision \(\min(w,j)\) and using \(m\le j\).

If \(k\le t\), then \(m\ge4k+3\ge2a+13\), impossible since \(2^m<4q<4\cdot723R^2\). If \(k>t\), we have \(2^{t+1}\le|R|\) and \(m\ge3t+k+4\). Now \(q\le1+2(3|R|/2)^2\) gives \(m<2a+5\). Together these [force](HawthornRange.lean) \(t+6\le a\). Thus \(61\cdot2^a\le64|2^t-R|\le67\cdot2^a\), giving the forbidden interval at \(b=2a+1\).

## Verification and scope

Lean 4.33.1 checks eight modules and 15 theorem reports using prebuilt dependencies. For a portable replay extract the complete Xeranthemum base with the latest additions and run `bash ember-next/hawthorn/verify-all.sh` with [the pinned dependencies](../camellia/README.md).

[Independent checks](check.py) sample 156,910 upper and 149,316 lower inputs. In 54,259 lower cases the final interval test is reached. These computations test arithmetic estimates only. The general [height estimate](INDEX.md) remains open. In particular the exclusion of equality still allows a nonzero difference divisible by the modulus.
