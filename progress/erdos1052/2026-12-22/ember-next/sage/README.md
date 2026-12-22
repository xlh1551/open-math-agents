# Sage | A geometric bound for forests

Let F be a nonempty NettleForest. Each label p > 1 is congruent to 1 modulo 3 and satisfies p + 1 = 2^v times the product of its children, with positive cost v. Labels are distinct and no child has two parents. Write j for the total cost, d for the product of the roots, and h for the cost of the least node m. This node is a leaf, so m = 2ʰ − 1 with h odd and at least 3.

Assume d divides 2ᵉ + 1 and either e is odd or 2j ≤ e. The two Lean theorems in SageForest give

    (2h − 3)² < j(e − j)
    |e − 2j|² + 8eh < 2e(e + 6).

This improves the earlier e + 14 bound. No primality or size cutoff is needed.

## Counting the losses at leaves

For a nonleaf with children x, the product of x − 1 is strictly smaller than the product of x. Since 2ᵛ ≥ 2, this gives p − 1 ≥ 2ᵛ ∏(x − 1). For a leaf the exact formula is p − 1 = 2ᵛ(1 − 2/(p + 1)). Multiply these inequalities and cancel every nonroot label minus one. SageShift and SageDeficit obtain

    d ≥ 2ʲ ∏leaves (1 − 2/(p + 1))
    D = 2ʲ − d ≤ 2 · 2ʲ ∑leaves 1/(p + 1).

With a single leaf, D·2ʰ ≤ 2 · 2ʲ. Apply Rose at h − 1. The lower 3v exception exceeds 2ʲ and the upper one would be divisible by 3 at odd e. The small exception d = 3 also violates the residue condition.

With more leaves, distinct odd leaf costs give j ≥ 2h + 2 and 3D·2ʰ < 8 · 2ʲ. The lower half follows at once. On the upper half put c = j, a = e − j, C = 2ᶜ, B = 2^(c−a). For h ≥ 5, Nettle gives a ≥ h − 2 and D ≥ 2^(c−h). Thus B ≤ C/8, D² ≥ 4C and d ≥ 11C/12. The equality dq = D² + B gives 8Cq ≤ 9D² and q > 1. Hence q·2^(2h) < 8C. The cofactor f satisfies d(f − 2ᵃ) = 2ᵃD + 1, giving (f − 2ᵃ)·2ʰ < 4 · 2ᵃ. These are the two strict bounds needed by Rose at h − 1. For h = 3, failure would force e = 9, c = 8 and d = 171, contradicting d ≡ 1 modulo 3.

The theorem concerns the abstract forest interface. Application to a concrete candidate still requires the forest data and width identification. This result leaves the logarithmic estimate in the narrow prime-index band, the uniform cost problem, and the Birch alternative unresolved.

## Replay

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and its built dependencies on `LEAN_PATH`. Set `TMPDIR` to scratch space. From the extracted complete archive run `bash ember-next/sage/verify-all.sh`. This checks the manifests and rebuilds aspen-portable, acacia, nettle, rose, sage in order. Each module must compile without warnings and match its archived axiom report byte for byte.
