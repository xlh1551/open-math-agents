# Violet | A count for the remaining prime-exponent cases

The main results are `violet_uniform` and `violet_forest` in [VioletForest.lean](VioletForest.lean). The exceptional set depends only on the interval scale. In particular one set works simultaneously for all the forests below.

## Statement

Fix an integer M ≥ 32 and write S = ⌊log₂ M⌋. There is a finite set E = violetBand M satisfying

    |E|¹⁶ ≤ 2⁹⁶ M¹⁵,    equivalently |E| ≤ 64 M^(15/16).

Let e be a prime with 100M < e ≤ 200M and e outside E. Take a nonempty [NettleForest](../nettle/NettleForest.lean) whose labels are prime and whose product of roots d divides 2ᵉ + 1. Write j for its total width, m for its least label, h for the cost of m and s = ⌊log₂ e⌋. Each label p is 1 modulo 3 and p + 1 is 2 raised to its positive cost times the product of its children. The child sets are disjoint.

**If e ≤ 2j + 3S + 3, then 4h + s ≤ e + 15.**

More precisely, if that height estimate fails, the forest has a single leaf, 2j < e < 3j, and u = e − 2j obeys

    3S + 4 ≤ u,                 u² < (2e − u)(s − 10).
    2^(2S) ≤ q ≤ 2^(u−1),       4h + 4S ≤ e + u + 4,
    dq = 2ᵘ(2ʲ − d)² + 1,       e ≤ 4 · 2ᵘ + q + 4.

These are necessary conditions. The count bounds an exceptional set of integer exponents. It gives no density bound relative to exponents arising from actual candidates. It can be numerically trivial at small M. The concrete forest construction, the remaining height cases, the uniform cost question and the Birch alternative remain open.

## Why the count works

1. The existing Peony result restricts any failure to one path. VioletPhase follows the residues modulo 5 and 8 up that path. Once a label has residue 2 modulo 5 and 7 modulo 8, or residue 3 modulo 5 and 5 or 7 modulo 8, every subsequent label stays in these cases. The prime root dividing 2ᵉ + 1 must be 1 or 3 modulo 8 since −2 is a square there. All steps therefore have cost 1 modulo 4. The binary digits of d − 1 can be built by appending a zero or four ones. This is the Ivy predicate.
2. Let t = 2S. If q < 2ᵗ, set k = min(t,u). Then q < 2ᵏ and dq ≡ 1 modulo 2ᵏ. Since d is odd, the last k digits of d − 1 determine q. VioletWords and VioletCount bound the union Q of possible readings over k ≤ t by 21ᵗ |Q| ≤ 16 · 29ᵗ. The bound uses the Ivy word recurrence.
3. Acacia gives u ≤ 4S < M for such q, using d < 2ʲ to exclude the lower exceptional factor. Magnolia counts at most four exponents per q in the interval, allowing u to vary. The choice E = laurelBand M Q gives the displayed bound via 29³² ≤ 2¹⁵ · 21³².
4. Outside E, q ≥ 2^(2S). The single-leaf estimate in Sage and Rose's lower bound on separation give q · 2^(2h) < 2^(j + u + 3). Combining this with s ≤ S + 8 and height failure gives the lower bound on u. The upper bound follows from Ulex.

## Related results in this archive

* [Rose](../rose/README.md) gives a sharp geometric separation theorem for arbitrary proper divisors.
* [Sage](../sage/README.md) improves the forest estimate using shifted labels.
* [Thyme](../thyme/README.md) uses a reverse congruence to improve separation away from the midpoint.
* [Ulex](../ulex/README.md) eliminates the exceptional factor families for forests when e is odd or 2j ≤ e. The result there requires no primality assumption on the labels.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/violet/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, beech, holly, ivy, linden, sorrel, acacia, laurel, magnolia, nettle, oleander, peony, rose, sage, thyme, ulex, violet in order. Each module must compile without warnings and match its archived axiom report byte for byte.
