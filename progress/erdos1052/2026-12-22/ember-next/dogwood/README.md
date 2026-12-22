# Shorter samples of the low bits

Use the [standing hypotheses](../camellia/README.md) and assume a restricted failure \(e+15<4h+s\), with \(s=\lfloor\log_2 e\rfloor\), \(j\) the bit length of \(d\) and \(h=\operatorname{bayHeight}(d)\). On the lower side \(e\ge2j\) put
\[
 u=e-2j,\quad g=e+4-4h,\quad 2m=u+g,\quad D=2^j-d,\quad q=(2^uD^2+1)/d .
\]
Here \(u\) is positive and odd. These are necessary conditions on hypothetical failures.

## Prime exponents

For every prime failure, [dog_prime](DogwoodPrime.lean) supplies the [Ginger record](../ginger/GingerData.lean) with
\[
 q+ek=3+2^u\pm2^{\lfloor(u+3)/2\rfloor}.
\]
The three numbers of trailing zero bits agree and satisfy
\[
 \boxed{v_2(d-1)=v_2(q-1)=v_2(ek-2)<(u+g)/4.}
\]
There is no further width restriction. For composite exponents on the lower side with \(g\le u\), the first equality and the same strict bound hold by [dog_coincide](DogwoodExact.lean) and [the inverse relation](../iris/IrisLower.lean).

The bound uses the fact that \(d\equiv1\pmod{2^w}\) is impossible when \(4w\ge u+g\) and \(g\le u\). Since \(dq\equiv1\pmod{2^u}\), the two numbers \(d,q\) are simultaneously \(1\) modulo every power up to \(2^u\). The prime equation makes \(ek\equiv2\) equivalent to \(q\equiv1\) up to precision \(\lfloor(u+3)/2\rfloor\). The strict bound puts the first differing bit within this precision. See [the modular equivalences](DogwoodOrders.lean).

## A general positive residue

Suppose \(d\equiv A\pmod{2^w}\) and
\[
 0<A\le2^p,\qquad 4p+g\le u,\qquad u+g+4p\le4w .
\]
Then [dog_extend](DogwoodExtend.lean) proves \(d\equiv A\pmod{2^{\lfloor u/2\rfloor+1}}\). Thus [dog_width](DogwoodWidth.lean) extends the joint restrictions of [Tamarisk](../tamarisk/README.md), [Tulip](../tulip/README.md), [Ursinia](../ursinia/README.md) and [Wallflower](../wallflower/README.md) to this precision. In particular
\[
 p\ge42,\quad A>4{,}157{,}528{,}342{,}528,\quad
 u\ge181,\quad 17w+3\le10u,\quad j\equiv1\pmod4,\quad g\ge7 .
\]
Taking \(A=1,p=0\) gives the unit exclusion used above. The shortened sample theorem concerns the positive residue \(A\). The earlier condition \(2w>u\) still applies to the signed result for \(-A\).

## Why more bits are forced

Factor \(d=A+2^n X\) where \(n\ge w\) and \(X\) is odd. It suffices to rule out \(2n<u\). Put \(L=A^2q-2A\). The size hypotheses and \(1<q<2^m\) give \(0\le L<2^{2p+m}\le2^{2n}\). The [factorization](DogwoodEarly.lean) becomes
\[
 d(d+L)=2^{2n}(X^2+2^{u-2n}A^2D^2).
\]
The parenthesis is odd. Hence \(d+L=2^{2n}Y\) with \(Y\) odd. Since \(L<2^{2n}\), shifting \(d-1\) right by \(2n\) gives \(Y-1\), an even prefix. The [prefix rule](../tamarisk/TamariskFactor.lean) makes \(Y\equiv1\pmod3\), as is \(d\). This forces \(3\mid L\).

The sample has at least \(p+1\) bits, so [Sycamore](../sycamore/SycamoreFifteen.lean) gives \(A\equiv1\pmod{15}\). Then \(L=A^2q-2A\) gives \(q\equiv2\pmod3\), [contradicting](DogwoodTail.lean) the two possible residues of \(q\).

## Checks

Lean 4.33.1 checks 8 modules and 18 theorem reports with prebuilt dependencies. Extract the complete Xeranthemum base and latest additions together, then run `bash ember-next/dogwood/verify-all.sh` with [the pinned dependencies](../camellia/README.md) for the portable chain.

[check.py](check.py) tests 2,580 factorizations, 131 short tails and 99,290 synthetic triples of valuations. These tests relax the path and witness assumptions. The [general height and cost problems](INDEX.md) remain open.
