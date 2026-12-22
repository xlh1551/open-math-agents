# Four small primes constrain the height

Under a putative failure let \(E=(3e+u)g-2u^2+12u\) with \(g=e+4-4h\) and \(u=|e-2j|\). [For every width](PlumeriaGap.lean),
\[
       32E\le5e\quad\Longrightarrow\quad h\equiv1\pmod{12},\qquad g\equiv1\pmod6 .
\]
Thus if \(g\not\equiv1\pmod6\) we have the strict bound
\[
               64u^2+5e<32\big((3e+u)g+12u\big).
\]
Indeed the hypothesis already implies \(2g<u\). It then forces the first five [Orlaya](../orlaya/README.md) labels to be prime. Jasmine gives \(h\equiv1\pmod4\). When \(h\equiv5\pmod{12}\), the label at index 4 is divisible by 13. When \(h\equiv9\pmod{12}\), the label at index 2 is divisible by 13. Each label exceeds 13.

## Longer chains

[For a chain](PlumeriaCycle.lean) of prime labels \(2^i(2^h-2)+1\) for \(0\le i\le a\), with \(h\ge5,\ h\equiv1\pmod4\), test each possible height residue against small prime divisors.

| Prime | Period | Sufficient last index \(a\) | Forced divisor of \(h-1\) |
|---:|---:|---:|---:|
| 13 | 12 | 4 | 12 |
| 11 | 10 | 6 | 10 |
| 19 | 18 | 15 | 18 |
| 29 | 28 | 21 | 28 |

[Lean checks the finite cases](PlumeriaPrimes.lean) by kernel reduction. Together they force \(1260\mid h-1\) as soon as \(a\ge21\). [Independent enumeration](check.py) lists a witness for each excluded residue and checks the combined period. See [portable](fresh.log) and [original](original.log) replays.
