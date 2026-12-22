# Why the cross terms cannot stand alone

Consider a quadratic polynomial \(aZ^2+bZ+c\) divisible by \(2^L\), with \(a\ne0\) and \(Z=\sum_{i\in S}2^if_i\). Suppose every nonempty subsum is nonzero and \(|S|<2^{s+1}\). Assign the constant position zero, a linear term its index \(i\), and an ordered pair the position \(i+j\). Assume the absolute value of each coefficient before multiplying by the associated power of two is at most \(2^n\). Put \(R=2s+6+n\).

[The exclusion theorem](XimeniaExclude.lean) concerns an interval \([x,y)\) with \(0<x,\ x+R\le y\le L\). It cannot have all these properties at once.

* There are no singleton indices in it.
* The ordered pairs in it are exactly the two products \(B\times E\) and \(E\times B\) for nonempty disjoint subsets of \(S\).
* Every such sum \(i+j\) lies between \(x+R\) and \(y-R\), inclusive.

## Proof

[Expansion](XimeniaTerms.lean) gives fewer than \(2^{2s+6}\) terms with the stated [size and divisibility bounds](XimeniaSize.lean). At any cut \(k\) preceded by a long enough empty interval, the [sum below the cut](XimeniaLow.lean) has absolute value less than \(2^k\). The terms above the cut and the total are divisible by \(2^k\), so this sum vanishes. Apply the argument at \(x+R\) and at \(y\), then [subtract](XimeniaBand.lean). This would make the sum over the middle interval zero.

But [the two products](XimeniaCross.lean) have combined value \(2a(\sum_{i\in B}2^if_i)(\sum_{j\in E}2^jf_j)\), which is nonzero. The hypotheses on the reduced representation and coefficients come from [Wallwort](../wallwort/README.md). Counting how often this obstruction applies remains a separate step.

[Integer tests](check.py) include 18,426 protected cuts and 2,448 instances of the cross-term identity. The local Lean replays use [portable](fresh.log) and [original](original.log) dependencies.
