import Ulmus53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

variable {K L : Finset ℕ} {z y : ℕ}

def urtP (X : Finset ℕ) : ℚ := ∏ q ∈ X, llbY q

def urtWeight (z : ℕ) (X : Finset ℕ) : ℚ :=
  3 * ((z : ℚ) * aubOdd (crlLabels 53) X) * urtP X / llpRate z

def urtNear (w : ℚ) : Prop :=
  ∃ k : ℕ, 999919/1000000 * 2^k ≤ w ∧ w ≤ 1000011/1000000 * 2^k

theorem urt_odd (one : ulmOne L K z) (zm : z ∈ crlLabels 53) :
    aubOdd (crlLabels 53) K = z * aubOdd (crlLabels 53) (K ∩ L) := by
  have id : K \ (K ∩ L) = K \ L := by
    ext q
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [←tus_odd (crlLabels 53) (show K ∩ L ⊆ K from inter_subset_left), id]
  congr 1
  change (∏ s ∈ crlLabels 53, s ^ ulmRest L K s) = z
  rw [prod_eq_single_of_mem z zm, one z zm, if_pos rfl, pow_one]
  intro s sm ne
  rw [one s sm, if_neg ne, pow_zero]

theorem urt_price (one : ulmOne L K z) (zm : z ∈ crlLabels 53)
    (price : tusBound K (K ∩ L)) : lotTail * urtP (K ∩ L) ≤ llpRate z * arnRatio K := by
  have eq (s : ℕ) (sm : s ∈ crlLabels 53) :
      charge K s - charge (K ∩ L) s = if s = z then 1 else 0 := by
    rw [←ulm_rest L K s, Nat.add_sub_cancel, one s sm]
  unfold tusBound at price
  rw [prod_eq_single_of_mem z zm, eq z zm, if_pos rfl, pow_one] at price
  · exact price
  intro s sm ne
  rw [eq s sm, if_neg ne, pow_zero]

theorem urt_rates (pair : (z = 17 ∧ y = 53) ∨ (z = 53 ∧ y = 17)) :
    z ∈ crlLabels 53 ∧ y ∈ crlLabels 53 ∧
    (999919:ℚ)/1000000 * llpRate z * llpRate y * (fmtRatio tmxH50.1 * (1+1/2^30)) ≤
      lotTail * urtP tlxU.toFinset := by
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

theorem urt_global :
    (2:ℚ)/3 < fmtRatio tmxH50.1 ∧
    1+(1:ℚ)/2^31 ≤ 1000011/1000000 * lotTail := by
  decide +kernel

theorem urt_nonneg {X : Finset ℕ} (sub : X ⊆ tlxU.toFinset) : 0 ≤ urtP X := by
  have big : ∀ q ∈ tlxU.toFinset, 1 < q := by decide
  exact prod_nonneg fun q qm => (llb_y_pos (big q (sub qm))).le

#print axioms urt_odd
#print axioms urt_price
#print axioms urt_rates
#print axioms urt_global
#print axioms urt_nonneg

end FiveSeedForest
