import Acer53Residue

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

variable {n j x y : ℕ} {S Y F : Finset ℕ} {r : ℚ}

/-- Test the two possible remaining sizes separately, using the
unreduced prefix price supplied by the search. -/
def acrFinish : NglFinish := fun j x y _ => decide
  (j ≤ 23 ∧ 2^32 ∣ y ∧ ¬Nat.ModEq 24 (acrM*(y/2^32)) (2*x) ∧
    (j ≤ 22 ∨ ¬Nat.ModEq 3 (acrM*y*2^28) (2^60*x)))

theorem acr_maximum (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (tail : nerTail false 60 (kdnOutside n S false) Y 58000 j r F) :
    (crdOutside n S \ Y).card ≤ 5+j := by
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [trx_high D large cost at60]
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  obtain ⟨sub, _, _, spent, _⟩ := tail
  have budget := kdn_budget D hb sub
  have full : kdnOutside n S false = crdOutside n S \ S := by simp [kdnOutside, clvDrop]
  have first := card_sdiff_add_card_eq_card sub
  have second := card_sdiff_add_card_eq_card (crd_cover D)
  have third := card_sdiff_add_card_eq_card
    (sub.trans (sdiff_subset.trans sdiff_subset : kdnOutside n S false ⊆ crdOutside n S))
  have five : S.card = 5 := by rw [shape]; decide
  rw [←full] at second
  omega

theorem acr_covered (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 22 ≤ ((crdOutside n S \ S).filter (yrrRoot n S)).card) :
    let H := crdOutside n S \ nrxPrefix (kdnOutside n S false) 58000
    27 ≤ H.card ∧ (H.card = 27 → ∀ p ∈ H, Nat.ModEq 48 (crdPower n p) 1) := by
  intro H
  let R := (crdOutside n S \ S).filter (yrrRoot n S)
  have core : S ∪ R ⊆ H := by
    intro p pm
    rcases mem_union.mp pm with sm|rm
    · refine mem_sdiff.mpr ⟨crd_cover D sm, fun h => ?_⟩
      exact (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp h).1).1).2 sm
    obtain ⟨m, hit⟩ := mem_filter.mp rm
    have big := ywx_complete D large cost at60 m hit
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp m).1, fun h =>
      (mem_filter.mp h).2.not_ge ((by decide : 58000 ≤ 2^24).trans big.le)⟩
  have sep : Disjoint S R := disjoint_left.mpr fun _ sm rm =>
    (mem_sdiff.mp (mem_filter.mp rm).1).2 sm
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  have low : 27 ≤ (S ∪ R).card := by
    rw [card_union_of_disjoint sep, five]
    exact Nat.add_le_add_left many 5
  refine ⟨low.trans (card_le_card core), ?_⟩
  intro size p pm
  have eq := eq_of_subset_of_card_le core (size.le.trans low)
  exact acr_residue D large cost at60 (eq.symm ▸ pm)

theorem acr_reject (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (many : 22 ≤ ((crdOutside n S \ S).filter (yrrRoot n S)).card)
    (reached : zzpReached acrFinish (kdnOutside n S false)) : False := by
  obtain ⟨j, x, y, J, r, price, tail, pass⟩ := reached
  unfold acrFinish at pass
  obtain ⟨cap, dyadic, small, big⟩ := of_decide_eq_true pass
  have max := acr_maximum D large cost at60 tail
  obtain ⟨low, same⟩ := acr_covered D large cost at60 many
  rw [tail.2.1] at price
  have bal := acr_balance D large cost at60 (tail.1.trans sdiff_subset) price
  by_cases h : (crdOutside n S \ nrxPrefix (kdnOutside n S false) 58000).card = 27
  · exact small (acr_small h dyadic (same h) bal)
  exact (big.resolve_left (by omega)) (acr_big D sdiff_subset (by omega) bal)

#print axioms acr_maximum
#print axioms acr_covered
#print axioms acr_reject

end FiveSeedForest
