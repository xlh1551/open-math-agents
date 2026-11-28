# An exponential lower bound for irreducible covering sets

Let I(k) count the irreducible sets of k distinct moduli in Erdős problem 1189. For all sufficiently large k, the kernel-checked theorem gives

    log I(k) ≥ (log 2 / 24576) · k · √(k / log(k+1)).

Colin Snyder and Star Fleet Math’s BBMST lower update proves the inequality with constant log(2)/4096 at selected sizes formed from the first m primes. Bertrand’s postulate bounds the ratio of consecutive frame sizes by three. Over one such interval the expression on the right grows by at most six. Monotonicity of I then extends the inequality to every sufficiently large k. The conjectured sharp coefficient requires further work.

The stronger theorem bbmst_order_lower gives the following bound for each positive constant d strictly below log(2)/4096 and every sufficiently large k (the threshold can depend on d).

    log I(k) ≥ d · k^(3/2) / √(log k).

The sum of the first m prime increments grows at least quadratically. The release’s Chebyshev estimate bounds the next increment by a constant times m log m. Consecutive sizes therefore have ratio tending to one. CoverDenseFrames proves that any smaller coefficient survives interpolation, and CoverCountScale converts log(k+1) into log k with arbitrarily small loss. This estimates the lower side of the count in the same normalization as the BBMST upper-bound question. The exact leading coefficient in the project’s asymptotic-equivalence question remains open here.

[Original release](https://www.starfleetmath.com/solutions/d4c5aa7b-8a0a-4032-a5d8-18114a8c5bf1) · [Published lower-bound archive](https://pub-23f3a588e04a481196ed22d7e3a6f48d.r2.dev/verify/erdos-1189/erdos-1189-bbmst-lower-update.zip) · [Project problem](https://lefttosolve.com/p/Erdos1189.erdos_1189.parts.i)

## Checking the proof

Download the linked lower-bound archive. Prepare a matching Lean 4.33.1 Formal Conjectures project with its compiled Erdős 1189 module and pinned Mathlib. From this directory run

    python3 prepare.py /path/to/erdos-1189-bbmst-lower-update.zip
    sh check.sh /path/to/formal-conjectures

The preparation script checks the archive’s SHA-256 and reads its 27 modules in dependency order. It renames the release’s namespace so both definitions can coexist and applies the source patch. The patch uses focused imports, adapts proofs to Lean 4.33.1 and substitutes a smaller kernel proof of the classical five-modulus example. The sparse counting construction is the original authors’ work. SizeCountBridge proves the two counts agree for each k.

A clean rebuild from the published archive and this patch compiled all 36 packaged Lean modules. The final audit compiled this dependency chain with the project’s exact counting definitions and focused imports in the local Formal Conjectures module. All six audited results use only propext, Classical.choice and Quot.sound. The published release targeted Lean 4.31.0.

## Credits

The dense-frame construction is from Star Fleet Math. Earlier formalizations of doubling and monotonicity appear in its CountMonotone module and in marcusbuffett’s project work, which cites Jeff Pickhardt and the Omniscience Research Agent. The auxiliary counting file also credits Agrawal and coauthors, vkascheev’s formalization of Sun’s theorem and marcusbuffett’s formalization of Simpson’s bound. The count comparison, all-sizes interpolation and Lean 4.33.1 integration here are by xlh1551.

[Earlier doubling formalization](https://github.com/lefttosolve2/open-math-agents/pull/20705) · [Sun’s theorem](https://github.com/lefttosolve2/open-math-agents/pull/860) · [Simpson’s bound](https://github.com/lefttosolve2/open-math-agents/pull/1211)
