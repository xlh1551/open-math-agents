# A stronger bound for gap 18

Use the [restricted hypotheses and notation](../boronia/README.md). Assume that the height inequality fails on the upper side \(e<2j\). Write \(\delta=2e-4h-2j\).

[**dor_width**](DoronicumRun.lean) proves that **gap 18 requires \(e\ge 2^{2543}\) and \(h\equiv 1\pmod {1260}\)**. For \(e\equiv1\pmod4\), every gap below 24 now requires \(e\ge2^{2534}\) and the same height residue.

Together with [Camassia](../camassia/README.md) and [Boronia](../boronia/README.md), this leaves **only one possibility below both \(e=2^{2534}\) and \(\delta=24\)**. It must have \(\delta=16,\ e\equiv3\pmod4,\ N=961\) and \(P_{56}=31\cdot2^{52}\). This possibility is still open here.

## The proof for the two depth-24 cases

Suppose \(P_{24}=2^{24}\) and \(N=2^{t-3}\) in one of Camassia's two rows. Choose the last \(a\) with \(P_a=2^a\) before the first excess. The digit at the next step forces \(4\mid a\). The square estimate from [Quillaja](../quillaja/README.md) gives \(2a\le m\). Keeping the offset \(t\) in the height bound gives
\[
\lfloor\log_2 e\rfloor\ge m+t+11\ge 2a+t+11.
\]

The key difference from the earlier small-\(t\) proof is that the initial prefix now has length at least 24. Even at \(t=12\) there are at least 14 binary places in the shift \(a+2-t\). The low residue at the cut is zero modulo 15 in both cases. These facts suffice to apply the rounding and digit arguments of [Rhodora](../rhodora/README.md) and [Stephanotis](../stephanotis/README.md).

The first nine digits after the cut force \(60\mid a\) and \(h\equiv1\pmod {60}\). The carry argument of [Vaccinium](../vaccinium/README.md) extends this to 27 digits, so the high labels pass the [Weigela](../weigela/README.md) tests modulo 19, 29 and 127. The resulting simultaneous congruences force \(1260\mid a\) and \(h\equiv1\pmod {1260}\). As \(a>0\), **dor_limit** gives \(e\ge2^{2542}\) for the depth-24 case at gap 16 and \(e\ge2^{2543}\) for gap 18.

This is a conditional bound. The general height inequality and Erdős 1052 remain open.

[Integer checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
