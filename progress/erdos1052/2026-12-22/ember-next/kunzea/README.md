# Both square bounds for all lower widths

[KunzeaSquare](KunzeaSquare.lean) proves that every [restricted failure](../camellia/README.md) with \(2j\le e\) satisfies
\[
                   (q-W)^2>W,\qquad (4W-q)^2>4W.
\]
Here \(j=\operatorname{bayWidth}(d),\ h=\operatorname{bayHeight}(d),\
 u=e-2j,\ w=j+u-2h,\ W=2^w\), and \(dq=2^u(2^j-d)^2+1\). This removes the width condition in [Euphorbia](../euphorbia/README.md). The second bound comes from [Waterlily](../waterlily/README.md). The bounds still allow \(W+\sqrt W<q<4W-2\sqrt W\).

## The last ordering

If \(z=q-W\) satisfies \(z^2\le W\), [Fuchsia](../fuchsia/README.md) gives
\[
 V=2^v,\quad A=1+V,\quad z=A+2^Ls,\quad s=1+2^i f,
 \qquad 4\mid v,\quad L\equiv i\equiv1\pmod4 .
\]
Here \(f\) and \(s\) are odd, \(4\le v<L,\ 2(L+i)<w\). [Ixia](../ixia/README.md) and [Joyweed](../joyweed/README.md) leave only \(u<L\), making \(\delta=Ad-1\) of exact order \(u\). Write \(B=2^u,\ t=L-u\). [Heliotrope](../heliotrope/README.md) gives
\[
 \delta=B(AX+2^r),\qquad AX+2^r\equiv d^2-2^t sd\pmod{2^{w-u}}
\]
where \(X\) is odd with runs of ones of length divisible by four, and \(u+r\) is an odd multiple of \(v\). If \(r\ge2\) then \(X\equiv1\bmod4\), impossible. So [KunzeaSetup](KunzeaSetup.lean) gives \(r=1,\ u\equiv3,\ t\equiv2\pmod4\). The available precision is \(w-u>u+2t\).

## When \(u<v\)

Then \(u=v-1,\ d=1+BX\). [KunzeaLow](KunzeaLow.lean) gives
\[
 (1-B^2(X-1)+2^t s B)(X+1)
   \equiv B^2-2^t s(1-B)\pmod{2^{w-u}} .
\]
The first factor is odd. If \(t\ne2u\) then the right side has order \(\min(t,2u)\equiv2\bmod4\). Otherwise its order is \(2u+\min(i,u)\), which is 1 or 3 modulo 4. In either case the order of \(X+1\) must be divisible by four, a contradiction.

## When \(u>v\)

Now \(u+1\ge3v\) and \(u+1\ne4v\). Since \(d\equiv1\bmod V\), \(d^2\equiv1\bmod 2V\). Comparing \(A(X+1)\) with \(d^2-1+V-2^tsd\) forces \(v<t\) and \(X+1=VJ\) with \(J\) odd. [KunzeaOrder](KunzeaOrder.lean) uses the even quotient \(\lfloor X/V\rfloor=J-1\) to obtain \(\nu_2(X+1+V)\equiv1\bmod4\).

[KunzeaIdentity](KunzeaIdentity.lean) gives
\[
 A^3(X+1+V)\equiv \delta(Ad+1)+(A^2-1)^2-2^ts A^2d
                    \pmod{2^{w-u}} .
\]
The three orders are \(u+1,2v+2,t\). The first exceeds \(2v+2\). Unless \(t=2v+2\), the visible minimum is 2 modulo 4. When equality holds, [KunzeaTie](KunzeaTie.lean) combines the final two terms as
\[
 V^4-2^t A(s-1)-2^t s A\delta .
\]
The last term has order \(t+u>u+1\). The three remaining orders are \(u+1,4v,t+i\). The first is an odd multiple of \(v\), the second an even multiple, and the third 3 modulo 4. Their minimum is at most \(4v\), below the available precision and never 1 modulo 4. This excludes the last case.

## Verification

[Arithmetic checks](check.py) cover 11,832 synthetic early roots with even quotient, including 45 cancellations when \(u<v\) and 135 when \(u>v\). Lean 4.33.1 used prebuilt [portable](fresh.log) and [original](original.log) dependencies.
