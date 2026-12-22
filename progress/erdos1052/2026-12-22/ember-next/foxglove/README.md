# A uniform upper-side bound for the signed residue

Assume [the standing hypotheses](../camellia/README.md). Write \(e=v_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2e\rfloor\). Here \(e<2j\). Let \(R\) be any integer congruent to \(2^{\lfloor e/2\rfloor}\) modulo \(e\).

**For either parity of \(j\), if \(|R|\le511\) then \(4h+s\le e+15\).** [FoxgloveFinish](FoxgloveFinish.lean) proves this without an upper cutoff on \(e\). The earlier [Elder](../elder/README.md) result covered 180. For even \(j\), [Eustoma](../eustoma/README.md) gives larger intervals.

## What a counterexample must satisfy

Suppose the height inequality fails. Put
\[
 u=2j-e,\quad t=(u+1)/2,\quad B=2^u,\quad g=e+4-4h,
 \qquad Q=B+(1-2^tR)^2 .
\]
Then **either \(8e<Q\)** or all of the following hold by [the alternative theorem](FoxgloveOffset.lean).
\[
  j\equiv1\pmod2,\qquad 3u+2\le g,\qquad 6B<11R^2,\qquad 2^g<128R^6.
\]
For comparison, Elder gave \(2^g<4608R^8\) when \(Q<e\).

[FoxgloveHeight](FoxgloveHeight.lean) gives a family of consequences. If \(s\ge u+16+2k\) and \(|R|<2^{9+k}\) for a natural \(k\), then \(j\) is odd and
\[
 u\le17+2k,\qquad 3u+2\le g\le59+6k.
\]
Indeed [the size estimate](FoxgloveWindow.lean) gives \(Q\le8e\) and \(u,g\) are odd. For \(e\equiv1\pmod4\), the room condition always holds for \(k=5\) by [Endive](../endive/EndiveWidth.lean). Thus \(|R|\le16{,}383\) implies \(u\le27\) and \(g\le89\) at a failure of that class.

## Two possible quotients

Let \(D=2^j-d,\ m=j+2-2h\). The failure supplies \(q=(D^2+B)/d<e\), with \(2^m<4q<4\cdot2^m\). We have \(Q\equiv q\pmod e\) by [the half-power identity](../elder/ElderResidue.lean), and \(Q\equiv q\equiv1+B\pmod8\). Since \(e\) is odd, \(Q=q\) or \(Q>8e\). Assume equality for the rest of the argument. Eustoma forces \(j\) odd.

### The obstruction for small \(2^t|R|\)

We prove \(2^t|R|\ge B\). Suppose the contrary. Write \(|R|=2^kW\), \(W\) odd, and set \(b=2^x,\ S=2^y,\ x=t+k-1,\ y=t-k\). [The size relations](FoxgloveShape.lean) give \(B=bS,\ 2W<S\le2b,\ 4\mid S\). Choose \(P=b\pm W\) and \(U=P+b(W^2-1)\) with sign opposite to \(R\), so \(q=B+1+4bU\).

The congruence \(d^2+B\equiv dq\pmod{2^j}\) holds to precision at least \(8bB^2\). Cancelling the odd factor \(d\) first modulo \(4b\) and then modulo \(4bB\) gives [a decomposition](FoxgloveDivide.lean)
\[
 d=1+4bY,\quad Y=U+BZ,\quad Zd\equiv Y\pmod{2B}.
\]
Here \(q\le d\) ensures \(Z\) can be taken nonnegative. Since \(Z\equiv Y\equiv P\pmod b\) and \(2B\mid4b^2\), [multiplication](FoxgloveProduct.lean) yields
\[
 Z+b+3bW^2\equiv P+B\pmod{2B}.
\]
Put \(F=W^2-1+SZ\), \(A=W^2-1+SP\). We have \(Y=P+bF,\ 4\mid F,\ P<2b,\ A<3B\), and
\[
 F+B(1+3W^2)\equiv A+BS\pmod{2BS}.
\]

### Two cuts of the binary expansion

The runs of ones in \(d-1\) have lengths divisible by four. The same holds for \(Y\) and \(F\) by [cutting at zeros](FoxgloveCuts.lean). In particular \(15\mid F,P\). [Reducing modulo \(4B\)](FoxgloveQuotient.lean) gives \(F=A+4BV\). If \(A\ge2B\), the even prefix \(2+4V\) of \(F\) is divisible by 15. But \(3\mid A\) because \(W^2\equiv b^2\equiv1\pmod3\), so this would force \(3\mid2B\). Hence \(A<2B\), the run condition passes to \(V\), and \(15\mid A\). Now \(W^2\equiv b^2\equiv1\pmod{15}\), so \(x\) is even and \(y\) odd. See [the carry argument](FoxgloveCarry.lean).

The remaining congruence reads \(4(V+1)+3(W^2-1)\equiv S\pmod{2S}\). Write \(r=v_2(Y+1)\), the length of the trailing run of ones in \(Y\), a positive multiple of four.

* If \(r+2\le y\), then \(2^{r+1}\mid b\), so \(Y\equiv\pm W\pmod{2^{r+1}}\). Their odd squares agree modulo \(2^{r+2}\). [Squaring](FoxgloveOrder.lean) gives \(W^2\equiv1+2^{r+1}\pmod{2^{r+2}}\), forcing [the impossible run](FoxgloveShort.lean) \(v_2(V+1)=r-1\).
* Otherwise \(W\equiv\pm1\pmod{S/2}\). The possibility \(W=S/2-1\) is divisible by 3. Thus \(W=1\) and [the other impossible run](FoxgloveLong.lean) has length \(y-2\), which is odd.

This proves [the obstruction](FoxgloveExact.lean) for both signs of \(R\).

## From the obstruction to the bound

Now \(Q\ge B+(B-1)^2\), and \(|R|>180\) handles the smallest \(B\). Since \(m\) is odd, [the comparison with Lantana](FoxgloveBand.lean) gives \(m\ge2u+1\) and \(8q>9B^2\). The relation \(2m=u+g\) gives \(g\ge3u+2\). [The final estimates](FoxgloveGrowth.lean) use \(16q\le33BR^2\) and \(2^gB<16q^2\) to give the stated bounds.

For \(|R|\le511\), take \(k=0\) in the size estimate, since \(s\ge u+16\). This forces \(u\le17\), so only \(1\le t\le9\) and \(181\le|R|\le511\) remain. [The kernel table](FoxgloveTable.lean) checks all 5,958 pairs with [Dill's recursion](../dill/DillTail.lean). Each candidate fails the quadratic congruence along every allowed binary prefix.

## Checks

[The independent integer tests](check.py) lift the odd root one bit at a time. The 5,958 cases fail by step 30 of a budget of 56. The script also checks 20,802 lifts under relaxed hypotheses, including 17 with \(2B\le A<3B\). The Lean proofs use no Python results.

There are 17 modules and 48 theorem reports. For the portable chain, extract the complete Xeranthemum base and latest additions together and run `bash ember-next/foxglove/verify-all.sh` with [the pinned dependencies](../camellia/README.md). Separate replays of these modules use prebuilt dependencies. [The general height bound and cost problem](INDEX.md) remain open.
