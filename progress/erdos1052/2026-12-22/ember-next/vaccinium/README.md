# Extending the run through 28 binary digits

Under the standing restricted hypotheses with \(e<2j\) and \(2e-4h-2j<14\), [VacciniumCarry](VacciniumCarry.lean) proves **\(V_{28}=2^{28}-1\) and \(U_{27}=2^{27}-1\)**. The first follows from **vac_extend** at \(k=7\). The second is **vac_ones**.

The [base prefix](../stephanotis/README.md) is divisible by 11. Since [Trillium](../trillium/README.md) gives \(a\ge60\), it has at least eleven trailing zero bits. [Ursinia](../ursinia/README.md) therefore gives divisibility by 13 as well.

Suppose \(V_b=2^b-1\) with \(4\mid b,\ 0<b<60,\ b+9<a\). In the eight-zero case of [Urtica](../urtica/README.md), the next eight prefixes would have
\(V_{b+i}=(2^b-1)2^i\).
For each such \(b\), **vac_table** finds \(0\le i\le8\) for which 11 or 13 divides \(V_{b+i}+1\). This contradicts the prime test on the low prefix. Thus four more ones follow. Induction starts at \(V_4=15\), and \(V_{28}\le U_{28}+1\) forces the first 27 high digits.

[Independent checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
