# A common exponent bound for the five upper gaps below 24

Let \(n,S,d\) satisfy the [restricted five-prime hypotheses](../camellia/README.md). Write \(e=\nu_2(n)\), \(j=\operatorname{bayWidth}(d)\), \(h=\operatorname{bayHeight}(d)\), \(s=\lfloor\log_2 e\rfloor\) and \(\delta=2e-4h-2j\).

[**heb_width**](HebeLift.lean) proves that if \(e<2j\), \(4h+s>e+15\) and \(\delta<24\), then
\[
 h\equiv 1\pmod{68\,049\,921\,139\,200},
 \qquad s\ge136\,099\,842\,278\,414+\delta/2.
\]

In particular **no such failure exists for \(e<2^{136\,099\,842\,278\,414}\)**. The cutoffs below follow by substituting each possible gap from [Gaultheria](../gaultheria/README.md).

| Gap \(\delta\) | \(e\bmod 4\) | Minimum required \(\lfloor\log_2 e\rfloor\) |
|---|---|---|
| 0 | 3 | 136,099,842,278,414 |
| 8 | 3 | 136,099,842,278,418 |
| 10 | 1 | 136,099,842,278,419 |
| 16 | 3 | 136,099,842,278,422 |
| 18 | 1 | 136,099,842,278,423 |

These conditions give no upper bound on the exponent. The general height inequality and Erdős 1052 remain open.

## Why a long prefix forces a large modulus

1. Once Gaultheria removes the exceptional prefix, all five cases fit the [Doronicum](../doronicum/README.md) argument. Let \(a\) be the last depth before the high prefix departs from \(2^a\). We start with \(a>0\), \(1260\mid a\), \(h\equiv1\bmod1260\) and \(s\ge 2a+t+11\), where \(\delta=2t-6\).
2. At each multiple of four \(b=4,8,\ldots,532\), a break in the low run would produce eight zeros. Some \(i\) from 0 to 8 makes \(2^i(2^b-1)+1\) divisible by 11, 13, 29 or 37. The low prefix is already divisible by these primes by [Ursinia](../ursinia/README.md), so such a break would violate [Saffron](../saffron/README.md). This forces 536 low ones and then 535 high ones.
3. The high labels at positions \(0\le i\le535\) therefore equal
   \[
   2^i\bigl(2^a(2^h-1)-1\bigr)+1.
   \]
   No odd \(p\) with \(1<p\le2^{256}+1\) divides any of them. A prime factor of \(p\) would violate the same avoidance condition. This works even when a Fermat number is composite.
4. Given \(h\equiv1,\ a\equiv0\bmod v\), test their residues \(1+vX,vY\) modulo \(N=vr\), where \(2^N\equiv1\bmod p\). For every \(0\le X,Y<r\) except \((0,0)\), the certificate supplies a position \(i\) where \(p\) divides the label. Thus \(N\mid h-1\) and \(N\mid a\).

First use \(p=2^v+1,\ N=2v\) for \(v=4,8,16,32,64,128,256\). Then use \(N=p-1\) for the following tests.

| \(p\) | 67 | 101 | 131 | 163 | 197 | 419 | 443 | 523 |
|---|---|---|---|---|---|---|---|---|
| \(v\) | 6 | 20 | 10 | 18 | 28 | 22 | 26 | 18 |

The least common multiple of 1260 and the fifteen periods is \(K=68\,049\,921\,139\,200\). Since \(K\mid a\) and \(a>0\), substituting \(a\ge K\) into the bound on \(s\) proves the result.

## Verification

Each certificate stores \(i\) as a ten-bit digit starting at bit \(10(rX+Y)\) of a hexadecimal integer. Lean checks all 1,949 witnesses by kernel reduction. The independent [integer check](check.py) regenerates the first possible witness for each pair and compares the packed integers exactly.

[Lean source](HebeLift.lean) · [Portable replay](fresh.log) · [Original replay](original.log)
