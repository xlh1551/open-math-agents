import FiveNoFiveWeightTable
namespace FiveNoFive
open Finset

/-- Repetitions in a certificate list only enlarge its product. -/
theorem product_budget_list (xs : List ℕ) (U : ℕ → ℚ) (lower : ∀ p∈xs, 1≤U p) :
    (∏ p∈xs.toFinset, U p) ≤ (xs.map U).prod := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := lower a (by simp)
    have rest := fun p (pm : p∈xs) => lower p (by simp [pm])
    have next := ih rest
    simp only [List.toFinset_cons,List.map_cons,List.prod_cons]
    by_cases occurs : a∈xs.toFinset
    · rw [insert_eq_of_mem occurs]
      exact next.trans (le_mul_of_one_le_left (List.prod_nonneg (fun r rm => by
        obtain ⟨p,pm,rfl⟩ := List.mem_map.mp rm
        exact zero_le_one.trans (rest p pm))) ha)
    · rw [prod_insert occurs]
      exact mul_le_mul_of_nonneg_left next (zero_le_one.trans ha)

theorem certificate_list_budget (xs s : List ℕ) (kids : ℕ → List ℕ) (U V : ℕ → ℚ)
    (ok : xs.all (forestRow s kids U V) = true) :
    (∏ p∈xs.toFinset, U p) ≤ (xs.map U).prod := by
  apply product_budget_list
  intro p pm
  have h := List.all_eq_true.mp ok p pm
  simp only [forestRow,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1

end FiveNoFive
