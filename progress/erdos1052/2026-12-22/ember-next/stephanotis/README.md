# Digit and prime tests on the two excesses

Use the positions and excesses \(U_i,V_i\) from [Rhodora](../rhodora/README.md) for \(0\le i<a\). Both sequences truncate by binary shifts. Put \(Y=\lfloor(d-1)/2^u\rfloor,\ B=2^{a+2-T}Y\), and \(R=\{0,1,3,7\}\).

[StephanotisPrefix](StephanotisPrefix.lean) proves

* \(\lfloor(d-1)/2^{m-a-i-1}\rfloor=2^iB+V_i\).
* Both \(2^i-1-U_i\) and \(V_i\) reduce modulo 15 to elements of \(R\).
* \(V_1=1\) and \(11\mid B\). Every odd prime \(p\le41\) dividing \(B\) satisfies \(p\nmid V_i+1\).

The first identity follows from two applications of [Nerine](../nerine/README.md). [Monarda](../monarda/README.md) gives \(15\mid Y\). Since \(U_1=1\), the low residue excludes \(V_1=2\), so \(V_0=0\). This identifies \(B\) with an actual prefix of \(d-1\). It has at least nine trailing zero bits. [Ursinia](../ursinia/README.md) therefore forces \(11\mid B\), and [Saffron](../saffron/README.md) excludes divisibility of each rounded prefix by any such prime.

[Arithmetic checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
