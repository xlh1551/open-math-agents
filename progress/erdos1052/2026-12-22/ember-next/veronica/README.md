# Rational multiples of powers of two at all prime widths

[VeronicaHeight](VeronicaHeight.lean) is an exclusion criterion for the original height goal. Assume the restricted five-prime data and a divisor satisfying the zero-cost condition. For \(e=v_2(n)\) prime, set \(u=e-2j\) and \(g=e+4-4h\), using natural subtraction. Suppose \(A,C\) are odd positive integers,
\[
A,C\le 2^L,\qquad |Ae-C2^a|\le 2^L.
\]
If
\[
u+g+4L+3\lfloor\log_2(2g+3L+3)\rfloor+163
<2a+3\lfloor\log_2 a\rfloor ,
\]
then \(4h+\lfloor\log_2e\rfloor\le e+15\). This formulation has no restriction on the relative sizes of \(u\) and \(a\). [Uvularia](../uvularia/README.md) retains a smaller logarithmic term when \(A\le C\) or \(u\ge a+2\). The criterion does not supply suitable \(A,C,a,L\) for an arbitrary prime.

## The missing range

Consider a failure with \(u\le a+1,\ L<a,\ a\ge2\), and write \(c=Ae-C2^a\). For the prime witness \(k\), set \(E=2^u-ek\) and \(2m=u+g\). The [defect bound](VeronicaDefect.lean) is
\[
2^m\le 9|E|,\qquad |E|<2^{m+1}.
\]
The upper estimate uses \(q<2^m\) and the size of the signed power \(2^{(u+3)/2}\). The lower estimate needs care if this power is subtracted from \(q\). For \(g=3\), [the quadratic inequality](VeronicaEdge.lean) implies \(9q\le8\cdot2^m\). In the other cases with a negative sign, [residue constraints](VeronicaGrade.lean) give \(g\ge9\). The power is then at most \(2^{m-3}\) while \(q>2^{m-2}\).

[VeronicaRange](VeronicaRange.lean) gives \(a\le L+u-2,\ k<2^{L+3}\). Consider
\[
D=A2^u-Ck2^a=AE+ck.
\]
Since \(k\) is even and \(u\le a+1\), we have \(2^u\mid D\).

* When \(D\ne0\), [separation](VeronicaSeparation.lean) yields \(2^u\le |D|<2^{L+m+1}+2^{2L+3}\).
* When \(D=0\), [oddness](VeronicaResonance.lean) forces \(u=a+1,\ Ck=2A\). Then \(CE=-2c\) and \(2^m\le18\cdot2^L\).

[Both cases](VeronicaNear.lean) imply \(u\le2L+g+2,\ a\le3L+g,\ 2a+2\le u+g+4L\). This supplies the complementary part of [VeronicaPrime](VeronicaPrime.lean).

Run `python3 -B check.py` for independent integer tests of both branches. The tests check intermediate inequalities on synthetic inputs. The proof uses Lean. See [the proof guide](INDEX.md) for the full context.
