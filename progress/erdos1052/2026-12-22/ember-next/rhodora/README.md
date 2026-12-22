# Two rounded prefixes differ by at most one

Start with the [run of \(a\) zeros](../pachira/README.md) for an upper-side failure with gap below 14. Use the [record](../endive/README.md) and the prefixes \(P_k,n_k\) of [Jasione](../jasione/README.md). Define
\[
 U_i=P_{a+i}-2^{a+i},\qquad V_i=n_{a+i+1}-2^{a+i-1}.
\]
For **every \(0\le i<a\)** the subtractions are exact,
\(U_i<2^i\) and **\(U_i\le V_i\le U_i+1\)**.

[RhodoraInterval](RhodoraInterval.lean) proves these statements as **rdo_top** and **rdo_pair**. The shift by one between the two indices is essential. Set \(T=2^{a+i-1},\ p=P_{a+i+1},\ n=n_{a+i+1}\). [Quillaja](../quillaja/README.md) ensures both indices are available even at \(i=a-1\). Since \(P_a=2^a\), adding a bit gives \(4T+2U_i\le p\le4T+2U_i+1\). The strict bounds
\(p^2<16T(n+1),\ 16Tn<(p+1)^2\)
force \(T+U_i\le n\le T+U_i+1\) after expanding and using \((U_i+1)^2\le 4T\).

[Arithmetic checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
