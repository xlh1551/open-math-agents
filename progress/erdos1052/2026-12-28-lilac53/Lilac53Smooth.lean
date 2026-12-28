import Lilac53Pair

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

/-- Only the listed child keys and 28 smooth multipliers remain. The
price a on parents need only dominate one on the forest. -/
theorem llb_complete {n : ℕ} {S W : Finset ℕ} {a : ℕ → ℚ}
    (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (ap : ∀ q ∈ W, 1 ≤ a q)
    (check : ∀ q ∈ llbKeys, ∀ k ∈ eybKs, ∀ r ∈ W, r+1 = q*k →
      llbRet q ≤ a r * llbY r) :
    (∏ q ∈ arn_terminals W, llbY q) ≤
      (∏ r ∈ W \ arn_terminals W, a r) * arnRatio W := by
  have pr (q : ℕ) (h : q ∈ W) : 1 < q := (ced_spec D (C.1 h)).1.one_lt
  refine evg_binary (b := llbBoost) D C
    (fun q h => (llb_y_pos (pr q h)).le) (fun q h => zero_le_one.trans (ap q h))
    (fun q h => llb_boost (pr q h)) (fun q h => llb_cancel (pr q h)) ?_ ?_
  · intro r rm q qm k edge rem supp
    have bound : llbRet q ≤ a r * llbY r := by
      by_cases wide : q ∉ llbKeys ∨ 2000 ≤ k
      · exact (llb_drop (pr q qm) (by omega) edge.ge wide).trans
          (le_mul_of_one_le_left (llb_y_pos (pr r rm)).le (ap r rm))
      push Not at wide
      rw [shape] at supp
      exact check q wide.1 k (eyb_smooth rem wide.2 supp) r rm edge
    rw [←llb_inverse (pr q qm)]
    exact mul_le_mul_of_nonneg_right bound (zero_le_one.trans (llb_boost (pr q qm)))
  intro r rm q qm p _ lt edge
  exact llb_pair (ap r rm) (pr r rm) (pr q qm) lt edge

#print axioms llb_complete

end FiveSeedForest
