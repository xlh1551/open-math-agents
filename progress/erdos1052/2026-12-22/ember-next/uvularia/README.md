# Prime exponents near rational multiples of powers of two

Assume a failure of the height bound at prime \(e\). Let \(u=e-2j,\ g=e+4-4h\). Take positive odd \(A,C\) and an integer \(c\) such that
\[
Ae=C2^a+c,\qquad A,C,|c|\le2^L .
\]
If \(u\ge a+2\) or \(A\le C\), [UvulariaPrime](UvulariaPrime.lean) proves
\[
2a+3\lfloor\log_2 a\rfloor
\le u+g+4L+3\lfloor\log_2(2g+3)\rfloor+163.
\]
The gap between the two sides can therefore exclude a failure even when \(A\ne1\).

## How the rational residue arises

The cases \(a\le L\) and \(a<2\) follow from the elementary logarithm bound. Otherwise \(C2^{a-1}\le Ae\). For \(A\le C\) this gives \(2^{a-1}\le e\), so the known \(u\ge \lfloor\log_2 e\rfloor+3\) gives \(u\ge a+2\).

Put \(r=u-a\ge2,\ w=\min(a,r),\ t=u-2w\) and \(2m=u+g\). The prime witness includes a multiplier \(k\equiv2\bmod4\) and a signed shift \(X\) with \(q+X+ek=3+2^u\) and \(|X|=2^{(u+3)/2}\). Define
\[
\Delta=A2^r-Ck.
\]
It is [2 modulo 4](UvulariaDistance.lean). The [exact identity and congruence](UvulariaIdentity.lean) are
\[
e\Delta=c2^r+C(q+X-3),\qquad ACq\equiv3AC+c\Delta\pmod{2^w}.
\]
With \(B=\max(2L+r,L+m)\), [UvulariaSize](UvulariaSize.lean) gives \(2^{a-1}|\Delta|<4\cdot2^B\). Consequently \(a\le B+1\) and \(|\Delta|<2^{B+3-a}\). For \(x=u+g+4L+2-2a\), [UvulariaRadius](UvulariaRadius.lean) bounds both the multiplier and the absolute residue by \(2^{x+3}\).

[UvulariaRecord](UvulariaRecord.lean) now applies the [Tuberose bound](../tuberose/TuberoseLog.lean) with \(S=\lfloor w/(g+t+1)\rfloor\). Use \(a\le(S+2)(2g+3)(x+1)\) and \(18\lfloor\log_2(x+1)\rfloor\le x+59\) to [obtain the result](UvulariaLog.lean).

The argument for \(\Delta\) uses \(r\ge2\). It leaves \(u\le a+1\) with \(A>C\) for a separate proof.

Run `python3 -B check.py` for integer tests of the bounds and identities. The examples test the intermediate equations. They do not purport to be unitary perfect numbers. See [the proof guide](INDEX.md).
