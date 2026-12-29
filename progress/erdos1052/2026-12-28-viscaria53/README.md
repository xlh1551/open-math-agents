# Seventeen residual searches at index sixty

Under FiveNoFive.Data, e = padicValNat 2 n ≥ 17, binary odd cost 13 and kdnM n S = 60, [vsa_complete](Viscaria53Complete.lean) shows that a proper divisor p ≥ 163 of e forces one of seventeen residual searches to have a solution. The conditional theorem vsa_prime gives e prime, e ≥ 163 and e ≡ 1 modulo 6 if all seventeen searches are ruled out. This package does not establish their impossibility.

## A narrow interval for each side

Write R for the product of q/(q+1) over a set of vertices. Split H = anchorForest into K = arnForest at p and V = H ∖ K. Let M be three times the product of the residual labels and the odd parts of q+1 on the selected keys of K. Put F = 11 · 17⁶ · 19² · 53³ · 79.

The exact balance equations give

    R(K) = T · (1 + 2⁻ᵖ),       T = 2ʲ / M,
    R(H) = C · (1 + 2⁻ᵉ),       C = 2⁶¹ / (3 F).

Here j is p minus the dyadic charge on K. As 2/3 < R(K) ≤ 1, the [shift comparison](Viscaria53Shift.lean) identifies j with the integer floor of log₂ M. The [interval proof](Viscaria53Interval.lean) uses the full binary identity to keep the relative tolerance δ = 1 + 2⁻⁵⁵. In particular, the narrower upper bound on R(H) follows from e ≥ 55. The complementary ratio R(V) = R(H)/R(K) lies between (C/T)/δ and (C/T)δ.

## Removing the selected keys

For either side let X be its selected keys and t its center T or C/T. Set P = R(X)/t. After removing X, the [remaining ordinary set W](Viscaria53Attach.lean) must satisfy

    1/δ ≤ P R(W) ≤ δ.

The associated pool A contains X and the available residual labels, as in [Violet53](../2026-12-28-violet53/README.md). Each [table row](Viscaria53Table.lean) stores A as a list and P as a positive numerator and denominator. The 22 proper states of [Verbena53](../2026-12-28-verbena53/README.md) admit a choice of one side each that needs just 17 distinct rows.

## Verification

The ordinary forest uses @tctx’s reachability construction in Left to Solve PR #72340. Five modules report eleven theorems. The [independent checker](check.py) reconstructs all 22 shifts, both centers, both pools and the matching row for each proper state. See the [log](independent.log).

Use Lean 4.33.1 and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` with its dependencies on `LEAN_PATH`. Run `bash verify.sh` with the pinned sibling directories or `PREBUILT=1 bash verify.sh` with `Violet53Complete` and its dependencies on `LEAN_PATH`. The independent calculation needs the adjacent Verbena53 package.

The [kernel replay](kernel.log) checked 36 declarations including 26 theorem declarations, with no omissions. The [audit](audit.py) permits only `propext`, `Classical.choice` and `Quot.sound`. The new modules passed two builds and kernel replays with compiled predecessors, including a clean build from the extracted archive.
