# What can follow a block of ones

Assume a restricted upper-side failure of gap below 14. Keep the excesses from [Rhodora](../rhodora/README.md). If \(4\mid b,\ b+9<a\) and \(V_b=2^b-1\), then

* either \(V_{b+4}=2^{b+4}-1\),
* or \(V_{b+8}=2^{b+8}-256\).

In words, the next four digits are all ones or the next eight are all zeros.

[UrticaBlock](UrticaBlock.lean) proves this in **urt_block**. Write \(X_i=2^i-1-U_i\). [Trillium](../trillium/README.md) lets us reduce the high labels modulo 7 and 31 to \(X_i+1\), so neither prime divides that quantity. By [Stephanotis](../stephanotis/README.md), \(X_i\bmod 15\) is in \(\{0,1,3,7\}\) and \(X_i\) truncates as a binary prefix.

Initially \(X_{b+9}\le512\). The residues at offsets 3 and 4 leave \(X_{b+4}\le7\) or \(X_{b+4}=15\). In the first case the low residue forces all ones. In the second, 31 excludes \(X_{b+5}=30\), so \(X_{b+5}=31\). The residue at offset 8 gives 255, then 7 excludes 510 at offset 9. Thus \(X_{b+9}=511\). Truncating the one-unit bounds on \(V_{b+9}\) proves the second case.

[Independent calculation](check.py) · [Portable replay](fresh.log) · [Original replay](original.log)
