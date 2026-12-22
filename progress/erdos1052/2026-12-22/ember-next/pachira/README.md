# At least sixteen leading zeros

Assume a restricted upper-side failure with \(2e-4h-2j<14\). Let \(D=2^j-d,\ X=2^{j-h}\). The number \(D/X-1\) has an initial run of **at least sixteen zero bits** after the binary point, counting up to the first 1. The length \(a\) is divisible by four. Equivalently,
\[
           2^{-a-1}\le D/X-1<2^{-a},\qquad 16\le a,\quad 4\mid a.
\]

[PachiraLength](PachiraLength.lean) proves this in floor form as **pac_start** for an [Endive](../endive/README.md) record with \(T\le9\), equivalent to the stated gap condition. [Monarda](../monarda/README.md) gives the initial pair \((256,64)\) and \(a\ge8\). The new argument excludes 8 and 12.

For every actual pair at depth \(k\le m\), **pac_node** verifies the tests. At \(k=m\), the terminal conditions hold by [Nymphaea](../nymphaea/README.md). If \(k<m\), both coordinates extend by one binary digit. By induction, **pac_walk** therefore forces a surviving path for every allowed search depth. This contradicts one of [Oenothera's six kernel computations](../oenothera/README.md) if \(a=8\) or \(a=12\).

See the [independent checks](check.py), [portable replay](fresh.log) and [original replay](original.log). The longer runs remain possible.
