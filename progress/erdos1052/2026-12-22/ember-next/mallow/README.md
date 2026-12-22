# Two simultaneous prefixes on the upper side

[MallowData](MallowData.lean) treats [restricted failures](../camellia/README.md) with \(e<2j\). In the upper-side data write \(w=m-2=j-2h,\ W=2^w,\ z=q-W\). If \(z^2\le W\), then there exist \(x,T,n\), with \(N=2^n\), such that

* \(n\ge6\) is even, \(x+z=N\), \(x\) is an odd multiple of 15, and \(0<2x<N\).
* Both \(x\) and \(T\) obey the [prefix rules](../lilac/README.md) at width \(n\).
* \(4NT<2z^2<4NT+5N\).

This formulation leaves a problem in integers with no divisor or exponent parameters.

## Why the parity changes

By [FuchsiaRead](../fuchsia/FuchsiaRead.lean), \(Y+z=2W(2^h-1)\) for a legal word \(Y\). It follows that \(z\equiv2W\bmod15\), hence \(3\mid q\). [MallowPhase](MallowPhase.lean) compares this with \(dq=(2^j-d)^2+2^u\) for odd \(u\) and \(d\equiv1\bmod15\). It forces odd \(j\), so \(w=j-2h\) is odd.

By the [cubic gap](../celandine/README.md), \(z>1\). The quotient is odd and the low run of \(Y\) forces \(z\equiv1\bmod16\), so \(z\ge17\). [MallowLength](MallowLength.lean) takes its bit length \(n\), giving \(N/2<z<N\) and \(2n\le w+1\). Set \(p=w+1-n\). Then
\[
       \lfloor Y/2^{n-1}\rfloor+2=2^{p+1}(2^h-1).
\]
[MallowComplement](MallowComplement.lean) uses the run condition to obtain \(4\mid p\), whence \(n\) is even. With \(x=N-z\), the high part \(Y-x=N(2^p(2^h-1)-1)\) is divisible by \(15N\). Thus \(x\) inherits the prefix conditions. The second integer \(T\) comes from [LilacSecond](../lilac/LilacSecond.lean).

## Verification

[Integer tests](check.py) cover six compatible phases, 1,089 legal first prefixes and 75 instances at the boundary \(2n=w+1\). The checks of the first prefix impose no condition on the second. Local Lean 4.33.1 used prebuilt [portable](fresh.log) and [original](original.log) dependencies.
