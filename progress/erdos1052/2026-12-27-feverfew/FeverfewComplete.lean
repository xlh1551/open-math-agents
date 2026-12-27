import FeverfewPrice

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable (m : EybMode) {n : ℕ} {S W T E : Finset ℕ}

def ffwCredit (m : EybMode) (q : ℕ) : ℚ := eybY m q * ffwDebit m q

theorem ffw_charge (V : Finset ℕ) (s : ℕ) :
    charge V s = ∑ q ∈ V, (q+1).factorization s :=
  Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)

theorem ffw_product (V : Finset ℕ) :
    (∏ q ∈ V, ffwDebit m q) = ∏ s ∈ crlLabels 53, ffwRate m s ^ charge V s := by
  unfold ffwDebit
  rw [prod_comm]
  apply prod_congr rfl
  intro s _
  rw [ffw_charge, prod_pow_eq_pow_sum]

theorem ffw_difference (sub : E ⊆ T) :
    (∏ q ∈ T \ E, ffwDebit m q) =
      ∏ s ∈ crlLabels 53, ffwRate m s ^ (charge T s - charge E s) := by
  rw [ffw_product]
  apply prod_congr rfl
  intro s _
  have eq : charge (T \ E) s + charge E s = charge T s := by
    rw [ffw_charge, ffw_charge, ffw_charge, sum_sdiff sub]
  rw [←eq, Nat.add_sub_cancel]

/-- A selected set E of terminals uses bare prices. Every other terminal
is priced with its own label factors. Only the label multiplicities left
after subtracting the selected shifts appear in the upper bound. -/
theorem ffw_complete (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (inside : W ⊆ T) (sel : E ⊆ arn_terminals W) :
    (∏ q ∈ E, eybY m q) * (∏ q ∈ arn_terminals W \ E, ffwCredit m q) ≤
      (∏ s ∈ crlLabels 53, ffwRate m s ^ (charge T s - charge E s)) * arnRatio W := by
  let L := arn_terminals W
  have leaves : L ⊆ W := filter_subset _ _
  have sub := sel.trans (leaves.trans inside)
  have price : (∏ q ∈ E, eybY m q) * (∏ q ∈ L \ E, ffwCredit m q) =
      (∏ q ∈ L, eybY m q) * (∏ q ∈ L \ E, ffwDebit m q) := by
    unfold ffwCredit
    rw [prod_mul_distrib, ←mul_assoc, mul_comm (∏ q ∈ E, eybY m q), prod_sdiff sel]
  have split : (L \ E) ⊆ W \ E := by
    intro q h
    exact mem_sdiff.mpr ⟨leaves (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have rest : (W \ E) \ (L \ E) = W \ L := by
    ext q
    simp only [mem_sdiff]
    have h : q ∈ E → q ∈ L := fun a => sel a
    tauto
  have eq : (∏ q ∈ W \ L, ffwDebit m q) * (∏ q ∈ L \ E, ffwDebit m q) =
      ∏ q ∈ W \ E, ffwDebit m q := by
    rw [←rest, prod_sdiff split]
  have cover : W \ E ⊆ T \ E := by
    intro q h
    exact mem_sdiff.mpr ⟨inside (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have le : (∏ q ∈ W \ E, ffwDebit m q) ≤ ∏ q ∈ T \ E, ffwDebit m q :=
    prod_le_prod_of_subset_of_one_le cover
      (fun q _ => zero_le_one.trans (ffw_debit m q)) (fun q _ _ => ffw_debit m q)
  have nn : 0 ≤ arnRatio W := prod_nonneg (fun _ _ => by positivity)
  rw [price, ←ffw_difference m sub]
  apply le_trans (mul_le_mul_of_nonneg_right (ffw_binary m D shape C)
    (prod_nonneg (fun q _ => zero_le_one.trans (ffw_debit m q))))
  rw [mul_right_comm, eq]
  exact mul_le_mul_of_nonneg_right le nn

#print axioms ffw_charge
#print axioms ffw_product
#print axioms ffw_difference
#print axioms ffw_complete

end FiveSeedForest
