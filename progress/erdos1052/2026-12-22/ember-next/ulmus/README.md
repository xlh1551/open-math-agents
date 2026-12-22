# Ulmus | A quadratic congruence limits the width

Let (e,d) be a [failure of the restricted height estimate](../poppy/PoppyData.lean), with j = bayWidth d. Fix an odd integer Q > 1, integers A,B and a natural number t. Write X = 2ʷ and C = 2ᵗ.

[UlmusQuadratic](UlmusQuadratic.lean) proves that **some K depending only on Q,A,B,t** has the following property. If e ≥ 8Q and

    (Q + AX + BX²)d ≡ 1 + CX²d² modulo 2ʲ,

then w < K or j < Kw. In particular, for these fixed coefficients, w and j/w cannot both grow without bound. No primality condition on e is needed for this implication. The intended application to exponents close to multiples of a power of two is a separate step.

## Expanding the quadratic

Define b₀ = 1, b₁ = −A and

    bₙ₊₂ = −A bₙ₊₁ − BQ bₙ + C ∑ᵢ₌₀ⁿ bᵢ bₙ₋ᵢ.

At any order N with w(N+1) ≤ j, [UlmusExpand](UlmusExpand.lean) gives

    Q^(N+1) d ≡ H = ∑ᵢ₌₀ᴺ Q^(N−i) bᵢ Xⁱ    modulo X^(N+1).

To see why, choose Y a multiple of X with QY ≡ X modulo X^(N+1). The oddness of Q allows this choice. With D = Qd, the equation becomes

    D ≡ 1 − AYD + Y²(CD² − BQD).

[UlmusHorner](UlmusHorner.lean) evaluates truncated sequences of integers at Y by Horner's rule. [UlmusProduct](UlmusProduct.lean) proves that convolution gives multiplication modulo Xⁿ at precision n. The coefficient recurrence therefore solves the equation successively to each precision through N+1. Multiplying by Qᴺ clears Y using QY ≡ X. [UlmusHomogeneous](UlmusHomogeneous.lean) carries out this step recursively.

## Selecting a coefficient

Fix a prime p dividing Q. Then p is odd, so p ∤ C. For every M there is an N in [M,2M] with p ∤ b_N. [UlmusInterval](UlmusInterval.lean) chooses the last index r ≤ 2M with p ∤ bᵣ. If r < M, the term at index 2r+2 reduces to Cbᵣ² modulo p. All other terms vanish because p divides Q or because one of the indices exceeds r. This contradicts maximality. See [UlmusDiagonal](UlmusDiagonal.lean).

## Controlling the lower digits

Set R = Q^(N+1), Z = Xᴺ and U = ∑ᵢ₌₀ᴺ Q^(N−i)|bᵢ|. Then |H| ≤ UZ and H ≡ Xᴺ b_N modulo p. In particular p ∤ H for the selected N. Write d = a+ZY₀ with 1 ≤ a ≤ Z. The congruence modulo ZX gives a signed integer β with

    H = Ra + Zβ,    |β| ≤ U+R,    p ∤ β,    RY₀ ≡ β modulo X.

[UlmusCarry](UlmusCarry.lean) and [UlmusWindow](UlmusWindow.lean) verify this, including N = 0. The numerator bound is independent of w.

Take M = vₚ(2^φ(Q)−1). By [Tarragon](../tarragon/README.md), the congruence now bounds w because Y₀ = ⌊(d−1)/2^(wN)⌋ and e ≥ 8Q ensures p < 2ʰ−1. Otherwise there were too few available bits, j < (N+1)w. Combining the two bounds proves the result. The general height inequality and Erdős 1052 remain open.

## Verification

Run `python3 -B check.py` for 20,580 coefficient intervals and 16,800 expansions. The tests compute d independently by iteration of the original quadratic, including 13,019 negative carries.

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run `bash replay.sh /absolute/empty/directory` with dependencies through Tarragon on LEAN_PATH. The 15 modules and 30 theorem reports were replayed on prebuilt portable and original dependencies. For the cumulative portable build use `bash verify-all.sh`. See [Kerria](../kerria/README.md) for the cache overlay. The supplement contains only Ulmus.
