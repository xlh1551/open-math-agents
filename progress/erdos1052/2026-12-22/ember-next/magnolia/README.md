# Magnolia · A sieve for divisors close to powers of two

## Main result

Start with `magnolia_log_growth` in MagnoliaLog.lean. Take integers A ≥ 0 and M ≥ 7. Set

    J = floor(log₂ M),    t = floor(log₁₅ J / 4).

Suppose t ≥ max(9,16A). There is one set E of integer indices in (100M,200M] with

    J^A · |E| < M.

For **every** e in that interval outside E, every divisor 1 < d < 2^e + 1 of 2^e + 1, and all nonnegative integers c,L with 2c > e and 2L + 2 ≤ M J^A,

    L · 2^c < |d − 2^c|²

unless e = 3u, c = 2u and d = 2^(2u) − 2^u + 1 for some u ≥ 2. In particular, this extra factor exception disappears on 3 ∤ e. It must be accounted for separately when counting indices. The factor is (2^(3u)+1)/(2^u+1), and its squared distance is already less than 2^c.

The result is unconditional. It requires neither prime e nor an assumption about a forest. For fixed A the threshold is extremely large. The count concerns the full interval of integer exponents. It gives no estimate for the proportion of possible unitary perfect number candidates in E. This distinction leaves Erdős 1052 open in this project.

## The stronger parameterized statement

In MagnoliaGrowth.lean, `magnolia_superlinear` takes t ≥ 9 and M ≥ 2^(15^(4t)). Set G = 2^(2t²). It proves G · |E| < M while allowing 2L + 2 ≤ M G, with the same interval and exception. For the t chosen above, J < 15^(4(t+1)) and J^A ≤ G. Both improvements therefore apply to the same E. The legal L range and its size can be read directly from the inequalities. For a fixed t, G is constant. Growth with M comes from increasing t.

## Proof guide

1. **Recover q.** Write e = a + c and u = c − a. A failure of the gap supplies d f = 2^e + 1 and an odd q ≤ 2L + 2 with d + 2^u f = 2 · 2^c + q. Apart from the explicit factor pair, Acacia gives 2^u ≤ 2q². Laurel gives an odd square root z with

       z² + 4 · 2^u = 4 · 2^c q + q².

   MagnoliaWide.lean and MagnoliaBand.lean extend the Laurel comparison to q ≤ 2^M while retaining u < M. They reuse Laurel's definitions of samples, groups and their union. Each q still accounts for at most four e values.
2. **One prime.** For odd m and any prime p dividing 2^m − 1, fix c,u modulo m. Modulo p, set x = q + 2 · 2^c and C = 4(2^(2c) + 2^u). Then (x − z)(x + z) = C. Odd m and 2^m = 1 imply C ≠ 0. Choose one z for each admissible q. The two maps q ↦ x ± z are injective because a nonzero factor determines its partner, hence x. The union of the images avoids 0. At the intersection the partner must be equal to the factor, which gives at most two roots of r² = C. Thus the number of admissible residues is at most (p + 1)/2 ≤ 2p/3. See MagnoliaLocal.lean and MagnoliaResidue.lean.
3. **Many primes.** For m = 15^h, each divisor n > 1 of m supplies a prime p dividing the cyclotomic value Φ_n(2). If p divided n, then p would divide 15 = 2^4 − 1, forcing the order of 2 to divide both 4 and m. This is impossible. Hence the order is exactly n, and different n require different primes. There are (h + 1)² − 1 ≥ h² choices. MagnoliaPrime.lean uses Mathlib's cyclotomic evaluation and primitive root theorems.
4. **Combine.** With h² such primes, their product P divides 2^m − 1. For 2^m ≤ R, each residue modulo P has at most floor(R/P) + 1 representatives in [0,R]. An injection into pairs of residues for coprime moduli multiplies the individual bounds. There are m² classes for (c,u) and at most four indices per q. MagnoliaCRT.lean, MagnoliaBox.lean and MagnoliaScale.lean give

       3^(h²) · |E| ≤ 8 · 2^(h²) · 15^(2h) · R

   when M ≥ 7, 2^(15^h) ≤ R and 2R² < 2^M. The last inequality ensures u < M.
5. **Choose the scale.** Take h = 4t, R = M G. The inequality G ≤ M makes R ≤ M², so the size condition follows for M ≥ 64. Using 8 < 9 gives 8 · 2^(h²) · 15^(2h) · G² < 3^(h²). One factor G pays for the larger range of q and the other reduces |E|. MagnoliaDensity.lean also proves a separate logarithmic estimate at R = M.

## Package layout

The complete archive has nine stages, 89 Lean modules and 295 theorem reports. The new stage contains 12 modules and 41 reports. Its fresh replay used the Aspen, Acacia and Laurel stage directories only. The prior forest results are retained in the full archive for comparison. The main arithmetic proof imports LaurelAny and reaches neither LaurelCount nor LaurelForest.

## Reproduction

Use Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Put Lean on PATH, the built Mathlib and its packages on LEAN_PATH, and select scratch space with TMPDIR. From the root of the combined archive run

```bash
bash ember-next/magnolia/verify-all.sh
```

The script checks each required manifest, compiles in a fresh directory and compares every axiom report with the archived copy. The permitted axioms are propext, Classical.choice and Quot.sound. The local audit.py also checks declaration coverage and rejects placeholders.
