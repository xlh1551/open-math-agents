# Complementary 60-bit blocks and divisibility of run lengths

[JuncusTiles](JuncusTiles.lean) proves a pattern throughout the two binary words from [Ilex](../ilex/README.md). [JuncusGap](JuncusGap.lean) separately restricts the length of any run of ones between two zero strings in prefixes of \(d-1\).

## The block theorem

Assume the [restricted five-prime hypotheses](../camellia/README.md), \(e=\nu_2(n)<2j\), \(4h+\lfloor\log_2 e\rfloor>e+15\) and \(\delta=2e-4h-2j<24\). Use [Hebe](../hebe/HebeLift.lean) to obtain a [DorRun](../doronicum/DoronicumRun.lean) with depth \(a\). Let \(C_i=2^i-1-U_i\) and \(V_i\) be the complementary high excess and the low excess in that record.

**At any multiple \(b\) of 60 with \(b+61<a\), the next 60 bits are all ones on one side and all zeros on the other.** In formulas, [jnc_blocks](JuncusTiles.lean) gives
\[
 (C_{b+60}, V_{b+60})=2^{60}(C_b,V_b)+(0,2^{60}-1)
 \quad\text{or}\quad
 2^{60}(C_b,V_b)+(2^{60}-1,0).
\]

At each boundary, both words vanish modulo \(2^{60}-1\) and their sum is \(2^b-1\). This holds at depth zero. Since \(15,11,13\) divide \(2^{60}-1\), tests at those moduli depend only on the newly appended bits. For suffixes \(c,v\) of length \(i\), the conditions are

* \(2^i-1\le c+v\le2^i\),
* \(c,v\bmod15\) both belong to \(\{0,1,3,7\}\),
* neither \(c+1\) nor \(v+1\) is divisible by 11 or 13.

The [finite calculation](JuncusWalk.lean) allows either next bit in each word. At depth 60 four candidate pairs remain. At 61, the six survivors truncate to precisely the two displayed pairs. Both restore the boundary conditions. Induction therefore covers every aligned block with the extra digit available.

## A test for an arbitrary run of ones

Here only the height failure assumptions in `PoppyBad e d` are needed. Let a prefix \(W\) of \(d-1\) end in at least \(k\) zeros. Suppose a second prefix equals
\[
 2^\ell\bigl(2^r W+2^r-1\bigr).
\]
This describes \(r\) ones followed by \(\ell\) zeros. The parameter \(r\) is named `n` in the Lean source.

[**jnc_period**](JuncusGap.lean) proves \(p-1\mid r\) whenever \(p\) is an odd prime with
\[
 \operatorname{ord}_p(2)=p-1,\quad 8p\le e,\quad p-2\le\min(k,\ell).
\]
The order condition gives every nonzero residue as a power of two. Apply [Ursinia](../ursinia/README.md) to each prefix. Both are multiples of \(p\), so cancellation gives \(p\mid 2^r-1\).

Three consequences are useful.

* If \(r>0\), \(g\le\min(k,\ell)\) and \(8(g+2)\le e\), no prime in \((r+1,g+2]\) has 2 as a primitive root.
* If \(e\ge65536\), both zero strings have length at least 60 and \(60\mid r\), then \(1260\mid r\). The two extra primes are 19 and 29.
* If \(e\ge65536\) and both zero strings have length at least 507, [jnc_many](JuncusOrders.lean) gives \(2528760948139150268710991174144187693300\mid r\) by the 27 orders from Ilex.

The interval conclusion depends on the two flanking strings. Proving that every small-gap failure produces such a run with \(g\) much larger than \(r\) remains open in Lean. The general height inequality and Erdős 1052 remain open.

[Integer checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log) · [Axiom audit](audit.py)
