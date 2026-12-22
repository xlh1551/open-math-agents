# A quantitative restriction on binary digits of divisors

The standalone theorem `aspen_pattern` in AspenPattern.lean uses only natural numbers. Suppose

    q ≥ 9,   2^u (f − 2^a)^2 + 1 = f q,   u ≥ 7 q^5.

Then the binary expansion of f contains 010, allowing leading zeroes. In detail, for some v the residue of f modulo 8·2^v lies in [2·2^v, 3·2^v). Equivalently `aspen_gap` bounds u when that block is forbidden. No primality hypothesis is needed.

## Application to Erdős 1052

Let e be the exponent of 2 in n. Assume the project's `anchorData k n S` and the negation of `BirchAlternative k`. The cost cap k is fixed. For all sufficiently large e, if d f = 2^e + 1 with both factors greater than 1 and e = a + c with a < c, put

    q = d + 2^(c−a) f − 2·2^c.

Then `aspen_uniform` gives q ≥ 9 and e < 2^(8 q^5). For every natural L with 2^(8 (2L+2)^5) ≤ e and every proper divisor d > 1 of 2^e+1, `aspen_divisor` gives

    L·2^c < (d − 2^c)^2     whenever 2c > e.

The remaining threshold depends on k and is independent of L. The project has no general bound on k and has not ruled out the Birch alternative. Erdős 1052 remains open.

The proof of `aspen_forest` in AspenForest.lean takes the four earlier results `yew_uniform`, `larch_linear`, `oak_pair`, and `willow_forbid` as explicit hypotheses. It checks the implication for arbitrary interpretations of the forest objects. The statements and three local definitions are extracted from the project sources. The adapter uses the divisibility by 3 from Larch to select the Oak path for f. Willow forbids 010 there. The archived proofs of those four hypotheses were checked previously. This replay does not rebuild the entire forest or import its objects.

## Arithmetic argument

Write H = 2^r − 1 = q^h t with q not dividing t, starting at r = φ(q). For h below 3, multiply r by q repeatedly to reach h = 3. At that height take j = 2. Above it take the first j with q^(2j) not dividing H times the j-th Catalan number. The Catalan recurrence bounds j and controls the divisor contributed by the last term of the truncated series.

For N = q^(2j+1) and the corresponding polynomial value P, AspenData proves N does not divide qHP, while N divides both DHP and H²P, with rD ≤ 2q^5. The same divisibility statements hold for the remainder z in N(f mod 2^l) = P + 2^l z. Its orbit has period N/gcd(N,Hz), an odd number at least 9. The vanishing of H²z modulo N makes the orbit linear. One step in the allowed range puts the rescaled remainder between N/4 and 3N/8. The depth estimate justifies every truncation and turns this interval into the forbidden digit block.

## Replay

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From this folder with the toolchain on PATH and Mathlib and its packages on LEAN_PATH, run

```bash
sha256sum -c SHA256SUMS
bash replay.sh "$(mktemp -d)"
```

The script checks the theorem reports against the archived logs and runs audit.py. The only permitted axioms are propext, Classical.choice and Quot.sound. Use a fresh directory for a full replay. In the original project, `python3 -B assemble.py --check` also verifies the source extraction. The standalone Lean files do not require the original project or the generator to compile.
