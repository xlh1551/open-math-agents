# Counting across all widths

The next conjectural target is an explicit estimate

    ⌊log₂ N⌋ × |{(e,d) exceptional with e ≤ N}| ≤ 160N.

No width filter is needed in the definitions. Use poppyPairs N 0 0 and the injective projection in Quill. This stage makes no claim that the counting proof has been checked.

Astra suggested a more direct argument than the recurrence in [Reed](../reed/NEXT.md). Take D = 2^b and call a positive integer rough if every prime factor exceeds D. The integer 1 is allowed. If 0 < y ≤ D^j with j ≥ 1, the number of rough divisors of y should be at most 2^(j−1). To see this, take a prime p > D dividing y if one exists. Each rough divisor either divides y/p or is p times a rough divisor of y/p. If no such prime exists, 1 is the only rough divisor.

Write a rough nonunit as zp for a rough z and a prime p > D. For fixed z the number of choices multiplied by b is at most 2⌊N/z⌋ by a Chebyshev estimate. Sum over rough z and interchange the order of summation. Each y from 1 to N contributes its number of rough divisors. Thus for N ≤ D^5 one expects b times the number of rough nonunits to be at most 32N.

Take t = ⌊log₂ N⌋ and b = ⌊t/5⌋+1. For t ≥ 160 put r = ⌊t/5⌋ ≥ 32. By induction from 32 try to show 128·16·25·(r+1)³ ≤ 2^r. Then bt·128D⁴t ≤ 2^t ≤ N. By Tansy, exponents having a factor between 2 and D are at most 128D⁴t, so their number multiplied by bt is at most N. The rough exponents contribute at most 32tN. Finally 1+32t ≤ 160b. For t < 160 use uniqueness alone.
