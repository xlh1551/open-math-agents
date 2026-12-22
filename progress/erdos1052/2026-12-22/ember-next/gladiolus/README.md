# Trailing zeros at all lower widths

Under [the standing hypotheses](../camellia/README.md) let \(e=v_2(n_0)\), \(j\) be the bit length of \(d\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2 e\rfloor\). Assume \(2j\le e\) and \(4h+s>e+15\). Put
\[
 u=e-2j,\quad g=e+4-4h,\quad m=(u+g)/2,\quad
 B=2^u,\quad D=2^j-d,\quad q=(BD^2+1)/d.
\]

[The lower theorem](GladiolusBound.lean) gives \(q\ne B+1\) and
\[
 \boxed{n=v_2(d-1)=v_2(|q-B-1|),\qquad n+\min(n,u)<m.}
\]
Here \(u\) is positive and odd. There is no restriction on the relative sizes of \(u,g\) or on the primality of \(e\). In particular for \(g\le3u\) we get \(4n<u+g\). [Dogwood](../dogwood/README.md) established this strict inequality for \(g\le u\), a range already covering all prime failures. For \(g>3u\) we get \(2n<g-u\). The [general height estimate](INDEX.md) remains open.

## The order can be read from the quotient

For every \(w\le j\) we have \(Bd^2+1\equiv dq\bmod 2^w\). Subtracting \(d(B+1)\) gives
\[
 d(q-B-1)\equiv(d-1)(Bd-1)\pmod{2^w}.
\]
The two factors \(d\) and \(Bd-1\) are odd. Thus \(q\equiv B+1\) and \(d\equiv1\) are equivalent at that precision. Since \(1<d<2^j\), [the orders agree](GladiolusOrders.lean). We may use Dogwood for \(g\le u\), so the proof below assumes \(g>u\), or equivalently \(m>u\).

## If the quotient exceeds \(B+1\)

Write \(a=q-B-2\), a positive odd number, and \(L=v_2(d+a)\). In fact [the length argument](GladiolusLength.lean) shows \(L<m\). The identity
\[
 d(d+a)\equiv (d-1)^2+Bd(d-1)\pmod{2^j}
\]
then proves the theorem. Indeed, if \(n+\min(n,u)\ge m\), both terms on the right vanish modulo \(2^m\), forcing \(L\ge m\). See [the divisibility argument](GladiolusIdentity.lean).

To prove the strict bound on \(L\), suppose \(m\le L\) and write \(d+a=2^LY\) with \(Y\) odd. Since \(a<2^m\), shifting \(d-1\) by \(L\) places gives the even prefix \(Y-1\). Its runs of ones have lengths divisible by four, giving \(Y\equiv1\pmod{15}\). Thus
\[
 2^L\equiv a+1\equiv B\bigl((2^j-1)^2-1\bigr)\pmod{15}.
\]
[The four-cycle](GladiolusPhase.lean) forces \(j\equiv2\pmod4,\ L\equiv u+3\equiv m+1\pmod4\). Also \(m-u\equiv j\pmod4\). By [Ursinia's run lemma](../ursinia/UrsiniaRun.lean), the bit length \(\ell\) of \(a\) satisfies \(\ell\equiv L\pmod4\). Hence \(\ell\le m-3\). If \(m\ge u+6\), this contradicts \(2^m<4q\). The only other possibility is \(m=u+2\).

For that boundary put \(v=m-\ell\equiv3\pmod4\) and \(X=2^{j-h}\). The [band inequality](../lantana/LantanaBand.lean) gives \(q-1<B(D/X)^2<q\). Using \(q=B+2+a,\ X\le D<2X\) gives
\[
 2^{v-2}(D-X)<X<2^{v+1}(D-X).
\]
One of \(i=v-1,v,v+1\) must satisfy \(X\le2^i(D-X)<2X\). The [binary restriction](../lantana/LantanaParent.lean) requires \(i\equiv1\pmod4\), excluding [all three positions](GladiolusPosition.lean).

## If the quotient is smaller

Write \(P=B+1-q\). Here \(2^m<4q\) forces \(m=u+1\), so \(j\equiv1\pmod4\) and \(q\equiv B+1\pmod{15}\). If \(n\ge u-1\), the inverse relation \(qd\equiv1\bmod B\) gives \(2^{u-1}\mid q-1\). The only possibility is \(q-1=B/2\), which [fails modulo 3](GladiolusSmall.lean).

Now \(n+2\le u\). Reducing the quadratic relation modulo \(2^{2n+2}\) and using the odd square of \((d-1)/2^n\) gives
\[
 d-1\equiv P+2^{2n}\pmod {2^{2n+2}} .
\]
If \(2n\ge m\) then \(P<B\le2^{2n-1}\), leaving an [isolated one](GladiolusNegative.lean) at bit \(2n\). This contradicts the run condition and finishes the proof.

## Verification

Lean 4.33.1 checks eight modules and 17 theorem reports. The two local replays use prebuilt dependencies. For a portable replay, extract the complete Xeranthemum base and latest additions together and run `bash ember-next/gladiolus/verify-all.sh` with [the pinned dependencies](../camellia/README.md).

[Independent arithmetic checks](check.py) cover 42,624 synthetic residues including 16,384 second-order congruences, all 64 phase triples and 1,955 boundary comparisons. These tests drop some witness assumptions. The Lean proof uses no test results.
