# Pointwise work after Woodruff

The next priority is prime e. The factor estimate becomes too weak at p = e. Retain all residue information in [Jade](../jade/README.md) to obtain a necessary value of the auxiliary multiplier k modulo 120 from e modulo 120 and u modulo 8. Use this for stronger lower bounds on 2^u. If u ≤ ⌊log₂ e⌋+6 then 16ek ≤ 17·2^u would give k ≤ 68, so an exact residue would determine k.

Then test the resulting congruence 3d ≡ 1+dek modulo powers of two against the forest restrictions in [Ivy](../ivy/README.md). Further possibilities include recovering the small quotient q modulo 120e and testing the square identity from Poppy. These steps are proposals here.
