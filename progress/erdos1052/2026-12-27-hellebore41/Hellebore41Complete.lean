import Hellebore41Price

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W T E : Finset ℕ}

def hlpCredit (q : ℕ) : ℚ := hlbY q * hlpDebit q

theorem hlp_charge (V : Finset ℕ) (s : ℕ) :
    charge V s = ∑ q ∈ V, (q+1).factorization s :=
  Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero q)

theorem hlp_product (V : Finset ℕ) :
    (∏ q ∈ V, hlpDebit q) = ∏ s ∈ crlLabels 41, hlpRate s ^ charge V s := by
  unfold hlpDebit
  rw [prod_comm]
  apply prod_congr rfl
  intro s _
  rw [hlp_charge, prod_pow_eq_pow_sum]

theorem hlp_difference (sub : E ⊆ T) :
    (∏ q ∈ T \ E, hlpDebit q) =
      ∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge E s) := by
  rw [hlp_product]
  apply prod_congr rfl
  intro s _
  have eq : charge (T \ E) s + charge E s = charge T s := by
    rw [hlp_charge, hlp_charge, hlp_charge, sum_sdiff sub]
  rw [←eq, Nat.add_sub_cancel]

/-- A selected set E of terminals uses bare prices. Every other terminal
is priced with its own label factors. Only the label multiplicities left
after subtracting the selected shifts appear in the upper bound. -/
theorem hlp_complete (D : Data n S) (shape : S = crlLabels 41) (C : chrClosed n S W)
    (inside : W ⊆ T) (sel : E ⊆ arn_terminals W) :
    (∏ q ∈ E, hlbY q) * (∏ q ∈ arn_terminals W \ E, hlpCredit q) ≤
      (∏ s ∈ crlLabels 41, hlpRate s ^ (charge T s - charge E s)) * arnRatio W := by
  let L := arn_terminals W
  have leaves : L ⊆ W := filter_subset _ _
  have sub := sel.trans (leaves.trans inside)
  have price : (∏ q ∈ E, hlbY q) * (∏ q ∈ L \ E, hlpCredit q) =
      (∏ q ∈ L, hlbY q) * (∏ q ∈ L \ E, hlpDebit q) := by
    unfold hlpCredit
    rw [prod_mul_distrib, ←mul_assoc, mul_comm (∏ q ∈ E, hlbY q), prod_sdiff sel]
  have split : (L \ E) ⊆ W \ E := by
    intro q h
    exact mem_sdiff.mpr ⟨leaves (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have rest : (W \ E) \ (L \ E) = W \ L := by
    ext q
    simp only [mem_sdiff]
    have h : q ∈ E → q ∈ L := fun a => sel a
    tauto
  have eq : (∏ q ∈ W \ L, hlpDebit q) * (∏ q ∈ L \ E, hlpDebit q) =
      ∏ q ∈ W \ E, hlpDebit q := by
    rw [←rest, prod_sdiff split]
  have cover : W \ E ⊆ T \ E := by
    intro q h
    exact mem_sdiff.mpr ⟨inside (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have le : (∏ q ∈ W \ E, hlpDebit q) ≤ ∏ q ∈ T \ E, hlpDebit q :=
    prod_le_prod_of_subset_of_one_le cover
      (fun q _ => zero_le_one.trans (hlp_debit q)) (fun q _ _ => hlp_debit q)
  have nn : 0 ≤ arnRatio W := prod_nonneg (fun _ _ => by positivity)
  rw [price, ←hlp_difference sub]
  apply le_trans (mul_le_mul_of_nonneg_right (hlp_binary D shape C)
    (prod_nonneg (fun q _ => zero_le_one.trans (hlp_debit q))))
  rw [mul_right_comm, eq]
  exact mul_le_mul_of_nonneg_right le nn

#print axioms hlp_charge
#print axioms hlp_product
#print axioms hlp_difference
#print axioms hlp_complete

end FiveSeedForest
