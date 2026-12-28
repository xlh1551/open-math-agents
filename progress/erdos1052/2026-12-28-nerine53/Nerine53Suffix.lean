import Nerine53Split

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- The suffix allows all spare slots at L and reserves eleven slots
above 2^28. It relaxes both child availability and mask compatibility. -/
def nerSuffix (L : ℕ) : List MyxRow → ℕ → ℚ
  | [], e => nrxPart L^e * nrxFar
  | (p,c,_)::R, e =>
    if c ≤ e then min (nerSuffix L R e) (nrxPart p * nerSuffix L R (e-c))
    else nerSuffix L R e

variable {b : Bool} {h : ChvVector} {L e : ℕ} {O W X F : Finset ℕ}
    {A : List ℕ} {R : List MyxRow} {r : ℚ}

theorem ner_part (p : ℕ) : 0 ≤ nrxPart p := by
  unfold nrxPart
  positivity

theorem ner_suffix (L : ℕ) (pend : nerPending W X R)
    (budget : (∑ p ∈ X, branchCost p) ≤ e) :
    nerSuffix L R e ≤ arnRatio X * (nrxPart L^(e - ∑ p ∈ X, branchCost p) * nrxFar) := by
  induction R generalizing X e with
  | nil =>
    have empty : X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p pm
      obtain ⟨C, hit, _⟩ := pend p pm
      exact List.not_mem_nil hit
    simp [empty, nerSuffix, arnRatio]
  | cons a R ih =>
    obtain ⟨p,c,C⟩ := a
    rw [nerSuffix]
    by_cases hit : p ∈ X ∧ branchCost p = c
    · obtain ⟨pm, cost⟩ := hit
      have sum := add_sum_erase X branchCost pm
      have le : c ≤ e := by omega
      rw [if_pos le]
      apply le_trans (min_le_right _ _)
      have rest := ih (e := e-c) (ner_pending pend) (by omega)
      apply le_trans (mul_le_mul_of_nonneg_left rest (ner_part p))
      have prod : nrxPart p * arnRatio (X.erase p) = arnRatio X :=
        mul_prod_erase X (fun q : ℕ => (q:ℚ)/(q+1)) pm
      rw [←mul_assoc, prod, show e-c-(∑ q ∈ X.erase p, branchCost q) =
        e-(∑ q ∈ X, branchCost q) by omega]
    have tail : nerPending W X R := by
      intro q qm
      obtain ⟨D, row, kids⟩ := pend q qm
      rcases List.mem_cons.mp row with eq|later
      · obtain ⟨rfl, he⟩ := Prod.mk.inj eq
        exact (hit ⟨qm, (Prod.mk.inj he).1⟩).elim
      exact ⟨D, later, kids⟩
    have bound := ih tail budget
    split
    · exact le_trans (min_le_left _ _) bound
    exact bound

/-- Both prefix comparisons are necessary on every path consistent
with the actual selection. The price r need not be reduced. -/
theorem ner_price (ok : nerPossible b h L O A R e r F) :
    0 ≤ r ∧ nrxU b h < r ∧ r * nerSuffix L R e ≤ nrxU b h * (1+1/2^500) := by
  obtain ⟨ctx, _, X, Y, used, dis, pend, _, spent, ratio⟩ := ok
  have budget := (ner_budget ctx used dis spent).1
  obtain ⟨_, strict, upper⟩ := ctx.tests
  have prod : arnRatio (nrxPrefix O L) = arnRatio Y * arnRatio X := by
    rw [←used]
    exact prod_union dis
  have rem : nrxSlots b (fmtBits h) - (∑ p ∈ nrxPrefix O L, branchCost p) =
      e - (∑ p ∈ X, branchCost p) := by
    rw [←used, sum_union dis]
    omega
  rw [prod] at strict
  rw [prod, rem, mul_assoc] at upper
  rw [ratio]
  have nn : 0 ≤ arnRatio Y := prod_nonneg fun _ _ => by positivity
  exact ⟨nn, strict.trans_le (mul_le_of_le_one_right nn (arn_upper X)),
    (mul_le_mul_of_nonneg_left (ner_suffix L pend budget) nn).trans upper⟩

#print axioms ner_part
#print axioms ner_suffix
#print axioms ner_price

end FiveSeedForest
