# An exponent bound for all three small gaps

For the [restricted five-prime case](../camellia/README.md), suppose \(e<2j\) and \(4h+\lfloor\log_2 e\rfloor>e+15\). If \(2e-4h-2j<14\), then
\[
  \boxed{e\ge2^{2534},\qquad h\equiv1\pmod{1260}.}
\]

[WeigelaCycle](WeigelaCycle.lean) states this directly in **wei_limit**. The result applies to all three gaps 0, 8 and 10 left by [Leucadendron](../leucadendron/README.md). It puts no upper bound on \(e\) and does not establish the general height inequality.

## Why the modulus increases

Let \(a\) be the [initial zero run](../pachira/README.md). [Vaccinium](../vaccinium/README.md) gives \(U_i=2^i-1\) up to depth 27 by truncation. Hence the 27 high labels are
\[
             2^i\big(2^a(2^h-1)-1\big)+1,\qquad i=1,\ldots,27 .
\]
By [Saffron](../saffron/README.md) none is divisible by 19, 29 or 127. From [Trillium](../trillium/README.md), both \(a\) and \(h-1\) are multiples of 60.

* Reducing modulo 19, it suffices to know \(h,a\) modulo 18. There are three choices each. **wei_small** leaves only \((1,0)\).
* Reducing modulo 29 and 127, it suffices to know \(h,a\) modulo 28. There are seven choices each. **wei_large** again leaves only \((1,0)\).

Both tables use Lean kernel evaluation. Combining 60, 18 and 28 gives least common multiple 1260. Since \(a>0\), [Quillaja](../quillaja/README.md) gives \(\lfloor\log_2 e\rfloor\ge2a+14\ge2534\).

[Independent checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
