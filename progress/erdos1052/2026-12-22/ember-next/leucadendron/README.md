# Eliminating the upper width gap of 12

For a [restricted failure](../camellia/README.md) on the upper side \(e<2j\), put \(\delta=2e-4h-2j\). [LeucadendronWidth](LeucadendronWidth.lean) proves the following restrictions.

| Exponent | Possible \(\delta\) |
|---|---|
| \(e\equiv1\bmod4\) | 10 or at least 14 |
| \(e\equiv3\bmod4\) | 0, 8 or at least 14 |

Compared with [Endive](../endive/README.md), **12 has been ruled out for every exponent**. Also, every remaining case below 14 satisfies
\[
                  64(2^j-d)<65\cdot2^{j-h}.
\]

## Applying the prefix searches

Write \(u=2j-e,\ g=e+4-4h,\ 2m=u+g,\ T=m+1-u\). Then \(\delta=2T-6\). At \(T=9\), we have \(m=g-8\ge19\) and \(j-h\ge27\). The depth-17 search in [Kaempferia](../kaempferia/README.md) therefore applies to all three candidate starting values.

For \(T=3\) the starting value \(n_8=71\) requires \(e\equiv3\bmod4\), so \(m=g-2\ge25\) and \(m\equiv1\bmod4\). This leaves either \(m=25\), where the parity test applies, or \(m\ge29\), where the depth-27 test applies.

Thus for \(T\le9\) we always have \(n_8=\lfloor(q-1)/2^{m-8}\rfloor=64\). In particular \(q\le65\cdot 2^{m-8}\). The strict quadratic bound in [Lantana](../lantana/LantanaBand.lean) now gives the displayed inequality. No existence claim is made for the remaining values of \(\delta\).

See the [scalar checks](check.py), [portable replay](fresh.log) and [original replay](original.log). The full height inequality and Erdős 1052 remain open.
