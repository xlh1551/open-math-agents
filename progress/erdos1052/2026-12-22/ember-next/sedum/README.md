# Trailing zeros and the size of the last quotient

Let \(l=\nu_2(d-1)\), \(w=j\bmod u\), \(m=\min(w,u-w)\), \(v=u-2m\), and \(N=\lfloor j/u\rfloor+1\). For a putative failure with the lower-side quotient and any permitted [Muscari](../muscari/README.md) saving \(r\), assume
\[
                   l\le m,\qquad l<v.
\]
Then [the terminal quotient](SedumData.lean) satisfies
\[
                \nu_2(T-1)=l,\qquad l+m+2r<Ng.
\]
In particular [the width estimate](SedumData.lean) is
\[
                 2u(l+m+2r)+2wg<(e+u)g .
\]
At \(u>2g\) one can use \(r=0\), and \(4\min(m,v)\ge u+g\) suffices for the hypotheses by Gladiolus.

## Proof

Use [Reseda](../reseda/README.md) to retain the reverse congruence and both size bounds. One coordinate is congruent to \(-1\) modulo \(2^l\) by the reverse congruence. The product \(1+ab=2^mT\) gives [the other sign](SedumData.lean). Both [squares](SedumData.lean) are one modulo \(2^{l+1}\). Now \(qT=2^va^2+b^2\) and \(qd\equiv1\bmod 2^u\) give \(T\equiv d\bmod 2^{l+1}\). Therefore \(2^l<T\). Compare \(2^mT<2^{Ng-2r}\) to obtain the estimate.

[Arithmetic tests](check.py) checked the residue argument in 40,000 examples, including 1,289 with \(l=m\). They impose the product modulo \(2^m\) and the norm modulo \(2^u\), which need not give an exact terminal triple. See [portable](fresh.log) and [original](original.log) replays.
