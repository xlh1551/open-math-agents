# How many independently periodic pieces are needed?

Under a restricted height failure put \(s=\lfloor\log_2 e\rfloor\ge128,\ t=\lfloor\log_2 s\rfloor\). Partition the low \(L=j-h\) bits of any of \(2^j-d,d-1,d\) into periodic pieces with \(m\) internal cuts.

* If **each** period is at most \(\sqrt e\), then \(s^2\le32tm\).
* If each period factor \(2^q-1\) divides a common positive odd \(W\le2^p\) with \(p^2\le e\), then \(s^2\le20tm\). For example, take the product over distinct periods if their sum is at most \(\sqrt e\).

[Figwort](../figwort/README.md) and [Echinacea](../echinacea/README.md) imply the second result directly. For the first let \(p\) be a bound for each period with \(p^2\le e\). The product over pieces has exponent budget \((m+1)p\).

Assume \(32tm<s^2\). Then \(64(m+1)\le s^2<2^{2t+2}\), so [the budget estimate](GentianBudget.lean) gives \(((m+1)p)^2\le2^{4t-8}e\). Use Echinacea with \(v=4t-8\) to get \(s\le7+5t+4A\), where \(A^2\le(\lfloor t/2\rfloor+3)m\). Since \(3(7+5t)\le s\), this gives \(s\le6A\), contradicting the assumption by \(8(\lfloor t/2\rfloor+3)\le7t\).

[The Lean proof](GentianPieces.lean) allows a set of cuts as in [Xeranthemum](../xeranthemum/XeranthemumPieces.lean). [Arithmetic tests](check.py) check 65,603 rounding cases and 3,842 shift budgets. See [portable](fresh.log) and [original](original.log) replays.
