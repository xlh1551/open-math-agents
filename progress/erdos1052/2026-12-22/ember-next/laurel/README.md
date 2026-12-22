# Laurel · Counting exceptions on a doubling interval

Let M ≥ 7 and 100M < e ≤ 200M. For a divisor 1 < d < 2^e + 1 of 2^e + 1 and an integer c with 2c > e, consider the inequality

    L · 2^c < |d − 2^c|².                                   (1)

## Two bounds with different hypotheses

* **Unconditional.** For each 0 ≤ R ≤ M there is a set E of at most 4R indices in this interval. At every e outside E, (1) holds simultaneously for all 2L + 2 ≤ R and all indicated d and c, with the possible exception of e = 3u, c = 2u, d = 2^(2u) − 2^u + 1 for u ≥ 2. See `laurel_unconditional` in LaurelAny.lean. The other case of AcaciaPair has 2c < e, so it cannot arise here. For R = M this bound allows 4% of the full interval as exceptional indices, plus the explicit factor family. For R = o(M), 4R/M tends to zero.
* **With IvyInput e.** There is a single E in the interval satisfying |E|^32 ≤ 2^253 M^15. For all e outside E with IvyInput e, (1) holds simultaneously for all 2L + 2 ≤ M and all indicated d and c. This includes composite e and has no additional factor exception. See `laurel_exceptions` in LaurelCount.lean. The finite estimate `laurel_ratio` gives H |E| < M whenever 2^253 H^32 < M^17.

The count is over integer indices. The possible indices from a forest could themselves be sparse or concentrated in E. LaurelForest.lean gives the precise conditional implication under the same seven premises as Ivy and failure of the Birch alternative. It does not require eventual primality. The original Erdős problem 1052 remains open in this work.

## Why varying exponent gaps cost no extra factor

A failure of (1) supplies f, a and a positive odd q ≤ 2L + 2 with d f = 2^e + 1, a + c = e and d + 2^u f = 2 · 2^c + q, where u = c − a. Outside the explicit pair, Acacia gives 2^u ≤ 2q². Therefore u < M. Write z = |d − 2^u f|. Then z is odd, 2^c ≤ z² and

    z² + 4 · 2^u = 4 · 2^c q + q².

Fix q. Split the interval at 150M and group by the parity of c. Consider two samples in one group with larger exponents c and c + 2k and roots x and y. Put t = 2^k. If tx ≠ y, the difference between their squares has magnitude at least tx. The two displayed identities bound it above by 2 t² · 2^(3M), even with different gaps u and v. Thus c ≤ 2k + 6M + 2, impossible in one half of the interval. Hence tx = y. Oddness of y forces k = 0. The identities now force u = v and the original e values agree.

LaurelBand.lean implements this as |laurelBand M Q| ≤ 4 |Q| for any finite set Q of nonnegative q ≤ M. The definition uses a classical predicate on a finite range. The proof does not enumerate the range. Taking Q = [1,R] gives the unconditional result. Under Ivy, a low binary word of f fixes q by modular inversion, as in SorrelWords.lean. The Ivy word estimate already includes a factor of four, so 4 |sorrelQ M| ≤ ivySize M, which yields the stated power bound.

## What to read

Start with LaurelAny.lean and LaurelCount.lean for the two applications. LaurelCompare.lean checks separation of squares, and LaurelFiber.lean gives the four groups. AcaciaDistance.lean and AcaciaSharp.lean in the sibling acacia directory state the uniform relative gap and its necessary exceptional family.

The combined package contains 77 Lean modules with 254 axiom reports across eight stages. The first five Laurel modules use only Acacia, Aspen and Mathlib. LaurelCount and LaurelForest add the prior conditional results.

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH, the built Mathlib and its packages on LEAN_PATH, and select scratch space with TMPDIR. From the root of the combined archive run

```bash
bash ember-next/laurel/verify-all.sh
```

The script checks each required manifest, compiles in a fresh directory and compares every axiom report with the archived copy. The permitted axioms are propext, Classical.choice and Quot.sound. The local audit.py also checks declaration coverage and rejects placeholders.
