# All upper gaps below 24 require a very large exponent

Assume the [restricted five-prime hypotheses](../camellia/README.md), \(e=\nu_2(n)<2j\) and \(4h+\lfloor\log_2e\rfloor>e+15\). Here \(j\) is the bit length of \(d\), \(h\) is its height and \(\delta=2e-4h-2j\).

[**gau_width**](GaultheriaGap.lean) proves
\[
 \delta<24\quad\Longrightarrow\quad h\equiv1\pmod{1260},\qquad e\ge 2^{2534}.
\]
In particular, **if \(e<2^{2534}\), any such failure must have gap at least 24**.

| Gaps below 24 | Required \(e\bmod 4\) | Lower bound for \(e\) | Proof |
|---|---|---|---|
| 0 or 8 | 3 | \(2^{2534}\) | [Boronia](../boronia/README.md) |
| 10 | 1 | \(2^{2534}\) | [Boronia](../boronia/README.md) |
| 16 | 3 | \(2^{2542}\) | [Gaultheria](GaultheriaGap.lean) |
| 18 | 1 | \(2^{2543}\) | [Doronicum](../doronicum/README.md) |

These are necessary conditions. Existence at any listed gap is unknown. The full height inequality and Erdős 1052 remain open.

## How the last alternative is eliminated

[Camassia](../camassia/README.md) and [Doronicum](../doronicum/README.md) reduce the outstanding case to \(t=11,\ N=961,\ P_{56}=31\cdot2^{52}\). Let \(b\) be the last exact depth from [Euonymus](../euonymus/README.md). Write \(r=b-4\). [Fothergilla](../fothergilla/README.md) gives 49 initial ones in the excess. At each such depth \(i\), including zero, the high label is
\[
 2^{h+b+i}-31\cdot2^{r+i}-(2^i-1).
\]
No test prime can divide this label by [Saffron](../saffron/README.md).

1. Modulo 60 the pair \((h,r)\) is either \((1,0)\) or \((13,24)\). In the second case the label at \(i=2\) vanishes modulo 61. In the first case a test at 29 forces \((h,r)\equiv(1,0)\pmod{28}\). Thus \(420\mid r\) and \(b\ge424\).
2. The longer search now applies and gives 297 initial ones. Testing 59 leaves fourteen residue pairs modulo 348. Thirteen selected depths at 349 remove all but \((1,0)\). Hence \(h\equiv1\pmod{348}\).
3. Set \(Y=\lfloor(d-1)/2^u\rfloor\). The low prefix \(2^{b-10}Y\) has at least 57 trailing zero bits. The [gap lemma](../ursinia/README.md) at 59 forces \(59\mid Y\). The shift identity \(Y+f=2^{2h+9}+961\) then gives \(f\equiv 2^{11}+961=3009\equiv0\pmod {59}\).
4. As \(df=2^e+1\), this forces \(e\equiv29\pmod{58}\). But the [index restriction](../cassia/README.md) forbids any divisor of \(e\) congruent to 2 modulo 3, in particular 29. This contradiction excludes \(N=961\).

[Integer checks](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
