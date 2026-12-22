# A quadratic bound for a missing binary block

For natural numbers q ≥ 9, u, f, a satisfying

    2^u (f − 2^a)^2 + 1 = f q,

the absence of the binary block 010 in f implies **u < 1028 q²**. Leading zeroes count. The exact test for a block at v is

    2·2^v ≤ f mod (8·2^v) < 3·2^v.

See `beech_pattern` and `beech_gap` in BeechPattern.lean. These statements have no forest assumptions and require no primality.

## Consequence for the open problem

In the unitary perfect number investigation, fix the bound k on the project's forest cost and assume the negation of `BirchAlternative k`. Under `anchorData k n S`, write e for the exponent of 2 in n. There is a threshold b independent of L such that for e ≥ b the following results hold.

* For d f = 2^e + 1, d and f greater than 1, and e = a + c with a < c, put q = d + 2^(c−a) f − 2·2^c. Then q ≥ 9 and **e < 2^(1029 q²)**.
* If L is a natural number and 2^(1029 (2L+2)²) ≤ e, then **L·2^c < (d − 2^c)²** for every divisor 1 < d < 2^e + 1 of 2^e + 1 and every c with 2c > e.

In BeechDivisor.lean, `beech_uniform` and `beech_divisor` use the arithmetic condition `AspenInput e`. The theorem `beech_forest` derives this condition and the divisor result from four earlier results as explicit hypotheses, over abstract forest parameters. Those four statements are the archived Yew, Larch, Oak and Willow results identified in Aspen's README. The standalone build checks their use as hypotheses. It does not rebuild that earlier forest development. The cost and Birch assumptions remain unresolved.

## Why the search is shorter

The Aspen proof searches an entire orbit for a residue between one quarter and three eighths of the modulus. The new proof puts the first nine residues into eight equal intervals. Two land in the same interval, giving a signed step smaller than one eighth. Doubling the step until its size is at least one sixteenth costs a controlled number of bit positions. Then at most sixteen steps suffice. The congruence in `beech_descend` makes this argument work in decreasing bit lengths.

The other saving comes when the power of q dividing 2^r − 1 is small. At height two the shorter expansion already works unless some multiplier from 1 to 8 cancels the step. In that case the same multiplier raises the height to exactly three. This argument also works for composite q. The resulting exponent r is at most 8q², and the full search fits in the available 1028q² bit positions.

## Independent verification

The dependency is `erdos1052-aspen-portable-supplement-2026-12-21.tar.gz` with SHA256 `76f29f2ecac4782fa92e184fe3850593097972c8b0217e24ded5dba5c0376ef6`. With both folders under ember-next, run from this folder using Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` and its packages on LEAN_PATH.

```bash
bash verify-both.sh
```

The script checks checksums, rebuilds the two sets of modules in order, compares output with archived reports and audits theorem names and axioms. All Lean sources needed beyond Mathlib are included in the combined package.
