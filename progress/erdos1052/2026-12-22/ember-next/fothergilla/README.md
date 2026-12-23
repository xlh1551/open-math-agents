# Binary paths after the first change

Take the [Euonymus](../euonymus/README.md) branch with \(N=961\) and last exact depth \(b\). For \(k=b+i\) define
\[
 X_i=P_k-31\cdot2^{k-4},\qquad Z_i=n_k-961\cdot2^{k-10}.
\]
Write \(l=h\bmod60\) and \(r=(b-4)\bmod60\).

[**fot_first**](FothergillaReach.lean) proves that \(m\ge b+52\), that \((l,r)\) equals \((1,0)\) or \((13,24)\), and that the first 49 digits of the high excess are all ones. [**fot_second**](FothergillaReach.lean) proves that if \((l,r)=(1,0)\) and \(b\ge301\), then \(m\ge b+298\) and the first 297 digits are all ones.

## From the square bounds to a finite search

[FothergillaBand](FothergillaBand.lean) proves that each excess is nonnegative and less than \(2^i\). For \(i+3\le b\) the square interval therefore implies
\[
 31X_i < 32(Z_i+1),\qquad 32Z_i\le31(X_i+1).
\]
The low prefix is \(2^i B+Z_i\) for \(B=2^{b-10}\lfloor(d-1)/2^u\rfloor\). The gap forces 11 and 13 to divide \(B\), so neither can divide \(Z_i+1\).

At the final depth, \(m\equiv9\pmod{12}\) and \(8\mid Z_i\). The required square modulo 7 becomes \(Z_i^2+Z_i+3\). The two residues 0 and 1 for \(Z_i\) give 3 and 5, both impossible.

[FothergillaWalk](FothergillaWalk.lean) checks the two finite implications in the kernel. Each step appends one bit to each excess. It tests both the possibility of an earlier endpoint and all admissible children. [FothergillaReach](FothergillaReach.lean) proves by induction that genuine paths are covered. The [integer check](check.py) finds eight surviving states at depth 52 and three at 298 for the respective tests. These are counts in the finite search, with no claim that any state arises from an actual witness.

The second conclusion is conditional on its phase and length hypotheses. The general height bound and Erdős 1052 remain open.

[Portable replay](fresh.log) · [Original replay](original.log)
