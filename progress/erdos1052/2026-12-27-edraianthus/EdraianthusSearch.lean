import EdraianthusBound

open Finset
open scoped Nat BigOperators
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

abbrev edwKeep (U r : ℚ) (d : ℕ) (zs : List ℕ) : Prop :=
  U < r ∧ r * edwVal zs d * (58000/58001)^9 ≤ U * (1+1/2^500)

/-- Use the lower bound at each internal node, retaining the exact
original tests when there are no candidates left. -/
def edwWalk (U : ℚ) : List EclRow → List ℕ → ℚ → ℕ → Finset ℕ → Bool
  | [], _, r, d, _ => decide (eclKeep U r d [] ∧ eclLast U r d)
  | (p,c,C) :: ps, zs, r, d, F =>
    decide (edwKeep U r d zs) &&
    (edwWalk U ps zs.tail r d F ||
      (decide (c ≤ d ∧ ∀ q ∈ C, q ∈ F) &&
        edwWalk U ps zs.tail ((p:ℚ)/(p+1) * r) (d-c) (insert p (F \ C.toFinset))))

theorem edw_transfer {U : ℚ} (ps : List EclRow) (zs : List ℕ) (r : ℚ) (d : ℕ) (F : Finset ℕ)
    (ok : edwTable ps zs = true) (nn : 0 ≤ r) (small : d ≤ 37)
    (possible : eclWalk U ps r d F = true) :
    edwWalk U ps zs r d F = true := by
  induction ps generalizing zs r d F with
  | nil =>
    rw [edwWalk]
    rwa [eclWalk] at possible
  | cons a ps ih =>
    obtain ⟨p,c,C⟩ := a
    rw [eclWalk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at possible
    rw [edwWalk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    obtain ⟨⟨lt,bound⟩, branches⟩ := possible
    have next := edw_tail ok
    have le := mul_le_mul_of_nonneg_left (edw_bound ok small) nn
    refine ⟨⟨lt, (mul_le_mul_of_nonneg_right le (by norm_num : (0:ℚ) ≤ (58000/58001)^9)).trans bound⟩, ?_⟩
    rcases branches with skip|hit
    · exact Or.inl (ih _ _ _ _ next nn small skip)
    right
    rw [Bool.and_eq_true] at hit ⊢
    exact ⟨hit.1, ih _ _ _ _ next (by positivity) ((Nat.sub_le d c).trans small) hit.2⟩

def edwSearch (b : Bool) (v : ChvVector) (ps : List EclRow) (zs : List ℕ) : Bool :=
  let M := chvProduct 53 v
  let m := Nat.log2 M + 1
  edwWalk (ecpU b m M) ps zs 1 (m - (if b then 20 else 14)) ∅

theorem edw_search {b : Bool} {v : ChvVector} {ps : List EclRow} {zs : List ℕ}
    (ok : edwTable ps zs = true) (small : Nat.log2 (chvProduct 53 v)+1 - (if b then 20 else 14) ≤ 37)
    (hit : eclSearch b v ps = true) : edwSearch b v ps zs = true :=
  edw_transfer _ _ _ _ _ ok zero_le_one small hit

#print axioms edw_transfer
#print axioms edw_search

end FiveSeedForest
