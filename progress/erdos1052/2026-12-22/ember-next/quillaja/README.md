# A size restriction on all three small gaps

Let \(e\) be the exponent of 2 in the putative unitary perfect number. Assume the [restricted hypotheses](../camellia/README.md) and the upper side \(e<2j\). If \(2e<4h+2j+14\), then **every failure of \(4h+\lfloor\log_2 e\rfloor\le e+15\) requires \(e\ge2^{46}\)**. The three possible gaps below 14 are 0, 8 and 10 by [Leucadendron](../leucadendron/README.md).

[QuillajaScale](QuillajaScale.lean) proves this as **qja_limit**. Write \(F=2^a,\ D=2^j-d,\ X=2^{j-h}\), where [Pachira](../pachira/README.md) gives \(a\ge16\) and \(FD<(F+1)X\). In the [Endive](../endive/README.md) record put \(W=2^{m-2}\) and \(y=q-W\).

* [Pansy](../pansy/README.md) gives \(W<y^2\). The strict square interval gives \(F^2y<F^2+W(2F+1)\).
* Since \(F\ge4,\ W\ge128\), we get \(4Fy<4F+9W\) and \(y\ge8\). Thus \(7Fy<18W\). Squaring gives \(49F^2y^2<324W^2\), incompatible with \(F^2\ge8W\).
* Hence \(2^{2a}<2^{m+1}\), so \(m\ge2a\). The record has \(g=m+T-1,\ T\ge3\). Since \(g+12\le\lfloor\log_2 e\rfloor\), this proves \(\lfloor\log_2 e\rfloor\ge2a+14\).

See the [boundary checks](check.py), [portable replay](fresh.log) and [original replay](original.log). The argument leaves larger gaps and unbounded exponents open.
