# Ulex | Forest separation away from the midpoint

Use the finite forests of Sage. Write j for the sum of node costs, d for the product of the roots, and h for the cost of the least node. Assume d divides 2ᵉ + 1, with e odd or 2j ≤ e. Put u = |e − 2j|.

The Lean theorem `ulex_bound` proves the strict inequality

    u² < (2e − u)(e + 6 − 4h).

The result has no exceptional families. This improves the estimate from Sage off the midpoint. In particular, with s = floor(log₂ e), failure of 4h + s ≤ e + 15 requires u² < (2e − u)(s − 10). The inequality still allows a narrow region below the midpoint.

## Proof

On a path, use the Sage bound on d at precision h − 1 and apply Thyme. Sage excludes the two 3v cases and the isolated exception. For the 5v cases, the lower factor exceeds 2ʲ. The upper factor at odd e has residue 2 modulo 3 by the polynomial identity (X⁵ + 1)/(X + 1) = X⁴ − X³ + X² − X + 1 with X = 2ᵛ. This contradicts the product residue. For several leaves above the midpoint with h ≥ 5, use the two Sage estimates directly with ThymeMain. Below the midpoint, j ≥ 2h + 2 suffices.

For several leaves above the midpoint with h = 3, UlexShift keeps one extra unit from the nonempty root product. Replacing each root p by p − 1 reduces the product by at least one. This gives 3(2ʲ − d + 1)2ʰ < 8 · 2ʲ. A proper cofactor is at least three, so j ≥ e − 1 would force 3d ≤ 2 · 2ʲ + 1, a contradiction. Finally e − j ≥ 2 and j ≥ 8 give the required inequality.

These are statements about an abstract forest, which the investigator must still connect to the concrete candidate. They leave the original cost and Birch questions unresolved.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/ulex/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, acacia, nettle, rose, sage, thyme, ulex in order. Each module must compile without warnings and match its archived axiom report byte for byte.
