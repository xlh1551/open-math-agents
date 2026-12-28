import Lotus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Outside and binary starting prices after the free selection G. The
outside rate and correction retain the branch of the original data. -/
def mlwOutside (b : Bool) (v : ChvVector) (G : Finset ℕ) : ℚ :=
  (lrwRate^(if b then 22 else 16) *
    (hthTail 11 23 * cinPair b * (fmtRatio v * ∏ q ∈ lrwSet b, lrwW q))) /
  (lrwRate^fmtBits v * csmU b * ∏ q ∈ G, lrwW q)

def mlwBinary (v : ChvVector) (G : Finset ℕ) : ℚ :=
  (lotTail * ∏ q ∈ G, llbY q) / (fmtMu .primary v * (fmtRatio v * (1+1/2^30)))

/-- Purely numerical constraints on the charge vector and the two
selections. The low branch requires full payment at 11. -/
def mlwValid (b : Bool) (v : ChvVector) (G E : Finset ℕ) : Prop :=
  G ⊆ lotFreeOf b ∧ E ⊆ (lotPaidOf b).toFinset ∧ fmtTotal v = 12 ∧
  2 * 2^fmtBits v < 3 * chvProduct 53 v ∧
  (∀ s ∈ crlLabels 53, charge E s ≤ fmtGet v s) ∧
  (b = true → charge E 11 = v.1) ∧
  mlwOutside b v G * (∏ q ∈ E, 1/lrwW q) ≤ 1 ∧
  mlwBinary v G * (∏ q ∈ E, llpCredit q) ≤ 1

theorem mlw_keys (b : Bool) : ∀ q ∈ lotAvail b, 1 < q ∧ (q ∉ lrwSet b → lrwW q = 1) := by
  cases b <;> decide +kernel

theorem mlw_free (b : Bool) : ∀ q ∈ lotFreeOf b, ∀ s ∈ crlLabels 53, ¬s ∣ q+1 := by
  cases b <;> decide +kernel

theorem mlw_zero {b : Bool} {G : Finset ℕ} (sub : G ⊆ lotFreeOf b)
    {s : ℕ} (sm : s ∈ crlLabels 53) : charge G s = 0 := by
  rw [ffw_charge]
  exact sum_eq_zero fun q qm => Nat.factorization_eq_zero_of_not_dvd (mlw_free b q (sub qm) s sm)

theorem mlw_paid {b : Bool} {G E X : Finset ℕ}
    (sub : G ⊆ lotFreeOf b) (split : X = G ∪ E) (dis : Disjoint G E)
    {s : ℕ} (sm : s ∈ crlLabels 53) : charge X s = charge E s := by
  have eq : charge X s = charge G s + charge E s := by
    rw [split, ffw_charge, ffw_charge, ffw_charge, sum_union dis]
  rw [eq, mlw_zero sub sm, zero_add]

#print axioms mlw_keys
#print axioms mlw_free
#print axioms mlw_zero
#print axioms mlw_paid

end FiveSeedForest
