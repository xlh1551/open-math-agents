# The first 60-period restriction

For every restricted upper-side failure with \(2e-4h-2j<14\), [TrilliumPhase](TrilliumPhase.lean) proves
\[
          h\equiv1\pmod{60},\qquad 60\mid a,\qquad
          \lfloor\log_2 e\rfloor\ge134 .
\]
Here \(a\) is the initial run length from [Pachira](../pachira/README.md). Use **rdo_run** from [Rhodora](../rhodora/README.md) to obtain the record for **tri_phase**. The previous size bound from [Quillaja](../quillaja/README.md) was 46.

## Nine high digits suffice

By [Stephanotis](../stephanotis/README.md), \(V_1=1\) and \(V_4\) reduces modulo 15 to 0, 1, 3 or 7. As \(8\le V_4<16\), only 15 works. At depths 8 and 13 we use

* the inherited prefix of \(V\) and the residue of the current \(V\),
* \(U\le V\le U+1\),
* the high residue and the modulo-11 exclusion one position earlier.

The first step gives \(V_8=255\). The second gives \(U_9=\lfloor U_{13}/16\rfloor=511\). Truncation now yields \(U_i=2^i-1\) for \(1\le i\le9\).

Write \(L=2^a(2^h-1)-1\). The [high tests](../nymphaea/README.md) exclude divisibility of every \(2^iL+1\) in this range by 7, 11, 13, 31 and 41. All five primes divide \(2^{60}-1\). **tri_table** checks in the Lean kernel that only \((h,a)\equiv(1,0)\) survives among the 225 residue pairs allowed modulo four. As \(a\ge16\), we get \(a\ge60\), whence the size restriction.

[Independent calculation](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
