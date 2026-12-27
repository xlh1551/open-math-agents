import CelosiaWeight

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q : ℕ} {S : Finset ℕ}

noncomputable def cedPaid (n : ℕ) (S : Finset ℕ) :=
  (arn_terminals (anchorForest n S)).filter fun r => ∃ s ∈ S, s ∣ r+1

noncomputable def cedFree (n : ℕ) (S : Finset ℕ) :=
  (arn_terminals (anchorForest n S)).filter fun r => ¬ ∃ s ∈ S, s ∣ r+1

theorem ced_anchor (n : ℕ) (S : Finset ℕ) :
    anchorForest n S ⊆ (ordinary n S).erase 3 := by
  intro p pm
  exact mem_erase.mpr ⟨(mem_erase.mp pm).1, arc_ordinary n S pm⟩

theorem ced_split (D : Data n S) :
    (∏ q ∈ cedPaid n S, cedY q)*(∏ q ∈ cedFree n S, cedY q) ≤
      arnRatio (anchorForest n S) := by
  unfold cedPaid cedFree
  rw [prod_filter_mul_prod_filter_not]
  exact ced_weight D (ced_anchor n S)

theorem ced_form (D : Data n S) (h : q ∈ cedFree n S) :
    q.Prime ∧ ∃ v : ℕ, Odd v ∧ q+1 = 2^v := by
  obtain ⟨leaf, free⟩ := mem_filter.mp h
  obtain ⟨member, no⟩ := mem_filter.mp leaf
  have zero : oddCost S {q} = 0 := by
    apply sum_eq_zero
    intro s sm
    rw [singleton_charge]
    exact Nat.factorization_eq_zero_of_not_dvd (fun dv => free ⟨s, sm, dv⟩)
  have empty : (ordinaryChildren (anchorForest n S) q).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro r rm
    exact no r (mem_filter.mp rm).1 (mem_filter.mp rm).2
  have form := (mem_filter.mp (arc_terminal D member empty zero)).2
  obtain ⟨pr, res⟩ := ced_spec D (ced_anchor n S member)
  refine ⟨pr, branchCost q, ?_, form⟩
  apply Nat.odd_iff.mpr
  by_contra bad
  have even : branchCost q = 2*(branchCost q/2) := by omega
  have same := (show Nat.ModEq 3 (2^2) 1 by decide).pow (branchCost q/2)
  rw [←pow_mul, ←even, one_pow, ←form] at same
  change (q+1)%3 = 1 at same
  omega

theorem ced_large (D : Data n S) (h : q ∈ cedFree n S) (h7 : q ≠ 7)
    (h31 : q ≠ 31) (h127 : q ≠ 127) :
    ∃ v : ℕ, 11 < v ∧ Odd v ∧ q+1 = 2^v := by
  obtain ⟨pr, v, odd, eq⟩ := ced_form D h
  refine ⟨v, ?_, odd, eq⟩
  by_contra! low
  have vo := Nat.odd_iff.mp odd
  have cases : v = 1 ∨ v = 3 ∨ v = 5 ∨ v = 7 ∨ v = 9 ∨ v = 11 := by omega
  have lo := pr.two_le
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · omega
  · omega
  · omega
  · rw [show q = 511 by omega] at pr
    norm_num at pr
  rw [show q = 2047 by omega] at pr
  norm_num at pr

#print axioms ced_anchor
#print axioms ced_split
#print axioms ced_form
#print axioms ced_large

end FiveSeedForest
