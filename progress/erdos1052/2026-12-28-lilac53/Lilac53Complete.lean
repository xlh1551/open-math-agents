import Lilac53Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W T E : Finset ℕ}

def llpCredit (q : ℕ) : ℚ := llbY q * llpDebit q

theorem llp_product (V : Finset ℕ) :
    (∏ q ∈ V, llpDebit q) = ∏ s ∈ crlLabels 53, llpRate s ^ charge V s := by
  unfold llpDebit
  rw [prod_comm]
  apply prod_congr rfl
  intro s _
  rw [ffw_charge, prod_pow_eq_pow_sum]

theorem llp_difference (sub : E ⊆ T) :
    (∏ q ∈ T \ E, llpDebit q) =
      ∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge E s) := by
  rw [llp_product]
  apply prod_congr rfl
  intro s _
  have eq : charge (T \ E) s + charge E s = charge T s := by
    rw [ffw_charge, ffw_charge, ffw_charge, sum_sdiff sub]
  rw [←eq, Nat.add_sub_cancel]

/-- A selected set E of terminals uses bare prices. Every other terminal
is priced with its own label factors. Only the label multiplicities left
after subtracting the selected shifts appear in the upper bound. -/
theorem llp_complete (D : Data n S) (shape : S = crlLabels 53) (C : chrClosed n S W)
    (inside : W ⊆ T) (sel : E ⊆ arn_terminals W) :
    (∏ q ∈ E, llbY q) * (∏ q ∈ arn_terminals W \ E, llpCredit q) ≤
      (∏ s ∈ crlLabels 53, llpRate s ^ (charge T s - charge E s)) * arnRatio W := by
  let L := arn_terminals W
  have leaves : L ⊆ W := filter_subset _ _
  have sub := sel.trans (leaves.trans inside)
  have price : (∏ q ∈ E, llbY q) * (∏ q ∈ L \ E, llpCredit q) =
      (∏ q ∈ L, llbY q) * (∏ q ∈ L \ E, llpDebit q) := by
    unfold llpCredit
    rw [prod_mul_distrib, ←mul_assoc, mul_comm (∏ q ∈ E, llbY q), prod_sdiff sel]
  have split : (L \ E) ⊆ W \ E := by
    intro q h
    exact mem_sdiff.mpr ⟨leaves (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have rest : (W \ E) \ (L \ E) = W \ L := by
    ext q
    simp only [mem_sdiff]
    have h : q ∈ E → q ∈ L := fun a => sel a
    tauto
  have eq : (∏ q ∈ W \ L, llpDebit q) * (∏ q ∈ L \ E, llpDebit q) =
      ∏ q ∈ W \ E, llpDebit q := by
    rw [←rest, prod_sdiff split]
  have cover : W \ E ⊆ T \ E := by
    intro q h
    exact mem_sdiff.mpr ⟨inside (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have le : (∏ q ∈ W \ E, llpDebit q) ≤ ∏ q ∈ T \ E, llpDebit q :=
    prod_le_prod_of_subset_of_one_le cover
      (fun q _ => zero_le_one.trans (llp_debit q)) (fun q _ _ => llp_debit q)
  have nn : 0 ≤ arnRatio W := prod_nonneg (fun _ _ => by positivity)
  rw [price, ←llp_difference sub]
  apply le_trans (mul_le_mul_of_nonneg_right (llp_binary D shape C)
    (prod_nonneg (fun q _ => zero_le_one.trans (llp_debit q))))
  rw [mul_right_comm, eq]
  exact mul_le_mul_of_nonneg_right le nn

#print axioms llp_product
#print axioms llp_difference
#print axioms llp_complete

end FiveSeedForest
