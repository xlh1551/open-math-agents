import DimorphothecaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n q s : ℕ} {S V T : Finset ℕ}

theorem dpl_sub (n : ℕ) (S : Finset ℕ) : cedPaid n S ⊆ sourceForest n S 2 :=
  fun _ h => mem_of_mem_erase (ctr_member h)

/-- After removing V each unselected shift fits into every residual
valuation, even if its vertex is a nonterminal. -/
theorem dpl_out (sub : V ⊆ T) (qm : q ∈ T) (miss : q ∉ V) (s : ℕ) :
    (q+1).factorization s ≤ charge T s - charge V s := by
  have le := dml_mono (insert_subset qm sub) s
  rw [dml_sum, sum_insert miss, ←dml_sum] at le
  omega

theorem dpl_count (D : Data n S) (sub : V ⊆ cedPaid n S) :
    (cedPaid n S \ V).card ≤ ∑ s ∈ S, (charge (sourceForest n S 2) s - charge V s) := by
  let R := cedPaid n S \ V
  have paid (q : ℕ) (qm : q ∈ R) : 1 ≤ oddCost S {q} := by
    obtain ⟨s, sm, dv⟩ := (mem_filter.mp (mem_sdiff.mp qm).1).2
    have pos := ((D.repeated s).mp sm).1.factorization_pos_of_dvd (Nat.succ_ne_zero q) dv
    have le : charge {q} s ≤ oddCost S {q} :=
      single_le_sum (f := charge {q}) (fun _ _ => Nat.zero_le _) sm
    rw [singleton_charge] at le
    exact pos.trans_le le
  have first : R.card ≤ oddCost S R := by
    rw [cost_by_vertex]
    simpa only [sum_const, smul_eq_mul, mul_one] using
      (sum_le_sum (s := R) (f := fun _ => (1:ℕ)) (g := fun q => oddCost S {q}) paid)
  apply le_trans first
  apply sum_le_sum
  intro s _
  have add : charge R s + charge V s = charge (cedPaid n S) s := by
    rw [dml_sum, dml_sum, dml_sum]
    exact sum_sdiff sub
  have le := dml_mono (dpl_sub n S) s
  omega

theorem dpl_far (shape : S = crlLabels 53) (D : Data n S)
    (qm : q ∈ cedPaid n S \ (cedPaid n S ∩ ctoFiftyThree.toFinset)) : 32768 < q+1 := by
  obtain ⟨paid, miss⟩ := mem_sdiff.mp qm
  rcases cto_hit D (cis_left D paid) with small|big
  · rw [shape] at small
    exact (miss (mem_inter.mpr ⟨paid, small⟩)).elim
  exact big

theorem dpl_y (gt : 32768 < q+1) : 32767/32769 ≤ ctiY false q := by
  have le : (32769:ℚ) ≤ q+1 := by exact_mod_cast (show 32769 ≤ q+1 from gt)
  apply le_trans _ (cti_loss false q)
  linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<32769) le]

theorem dpl_tail (D : Data n S) (shape : S = crlLabels 53) :
    let V := cedPaid n S ∩ ctoFiftyThree.toFinset
    let T := sourceForest n S 2
    (∏ q ∈ V, ctiY false q) * (32767/32769)^(∑ s ∈ S, (charge T s - charge V s)) ≤
      ∏ q ∈ cedPaid n S, ctiY false q := by
  intro V T
  have sub : V ⊆ cedPaid n S := inter_subset_left
  have step := cyp_uniform (by norm_num : (0:ℚ) ≤ 32767/32769) (by norm_num)
    (dpl_count D sub) (fun _ h => dpl_y (dpl_far shape D h))
  apply le_trans (mul_le_mul_of_nonneg_left step
    (prod_nonneg fun _ h => (cti_y_pos false (cis_left D (sub h)).1.one_lt).le))
  rw [mul_comm, prod_sdiff sub]

#print axioms dpl_sub
#print axioms dpl_out
#print axioms dpl_count
#print axioms dpl_far
#print axioms dpl_y
#print axioms dpl_tail

end FiveSeedForest
