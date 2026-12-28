import Lavender53Outside

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

variable {n q : ℕ} {S V F K W : Finset ℕ} {b : Bool}

/-- The removed pair and the seven paid keys using 11 other than the
two forced exceptions. This set is empty in the high branch. -/
def lvdSkip (b : Bool) : Finset ℕ :=
  if b then {31,61,241,967,3343,4597,4663,5323,13903} else ∅

theorem lvd_hit (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (qm : q ∈ ordinary n S) (dv : 11 ∣ q+1) :
    q = 43 ∨ q = 373 :=
  eld_exhausted D large eq (mem_filter.mp qm).1 (arn_shifted_dvd D qm dv)

theorem lvd_skip (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (ha : b = true ↔ n.factorization 11 = 2) (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    Disjoint (lvdSkip b) (anchorForest n S ∪ kdnOutside n S b) := by
  apply disjoint_left.mpr
  intro q qm hm
  by_cases on : b = true
  · have pair : q ∉ clvDrop b := by
      rcases mem_union.mp hm with am|om
      · have drop := (ecp_drop D hb).trans
          (show csmJ n S (deuBig n S) ⊆ crdOutside n S \ S from sdiff_subset)
        exact fun hit => (mem_sdiff.mp (mem_sdiff.mp (drop hit)).1).2
          (mem_insert_of_mem (mem_of_mem_erase am))
      exact (mem_sdiff.mp om).2
    have ordinaryQ : q ∈ ordinary n S := by
      rcases mem_union.mp hm with am|om
      · have sub : sourceForest n S 2 ⊆ ordinary n S := filter_subset _ _
        exact sub (mem_of_mem_erase am)
      exact mem_of_mem_erase (lvd_sub D b om)
    have facts : ∀ r ∈ lvdSkip true \ clvDrop true, 11 ∣ r+1 ∧ ¬(r = 43 ∨ r = 373) :=
      by decide +kernel
    rw [on] at qm pair
    obtain ⟨dv, no⟩ := facts q (mem_sdiff.mpr ⟨qm, pair⟩)
    exact no (lvd_hit D large (ha.mp on) ordinaryQ dv)
  simp [lvdSkip, on] at qm

/-- Every occurrence of 11 in the binary shifted product is already
visible in the terminal set as soon as both exceptional keys are listed. -/
theorem lvd_visit (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (keys : {43,373} ⊆ V)
    (qm : q ∈ sourceForest n S 2) (dv : 11 ∣ q+1) :
    q ∈ arn_terminals (anchorForest n S) ∩ V := by
  have sub : sourceForest n S 2 ⊆ ordinary n S := filter_subset _ _
  have kind := lvd_hit D large eq (sub qm) dv
  have ne : q ≠ 3 := by omega
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨ne, qm⟩, ?_⟩,
    keys (by rcases kind with rfl|rfl <;> decide)⟩
  intro r rm div
  have first := mem_of_mem_erase rm
  obtain ⟨pr, res⟩ := ced_spec D (mem_erase.mpr ⟨(mem_erase.mp rm).1, sub first⟩)
  have small := Nat.le_of_dvd (Nat.succ_pos q) div
  have test : ∀ p ∈ range 375, 1 < p → p % 6 = 1 → p ≠ 187 → ¬p ∣ 44 ∧ ¬p ∣ 374 :=
    by decide +kernel
  have no := test r (mem_range.mpr (by omega)) pr.one_lt res
    (fun e => (by decide : ¬Nat.Prime 187) (e ▸ pr))
  rcases kind with rfl|rfl
  · exact no.1 div
  exact no.2 div

theorem lvd_charge (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (eq : n.factorization 11 = 2) (keys : {43,373} ⊆ V) :
    charge (arn_terminals (anchorForest n S) ∩ V) 11 = charge (sourceForest n S 2) 11 := by
  have sub : arn_terminals (anchorForest n S) ∩ V ⊆ sourceForest n S 2 :=
    fun _ h => mem_of_mem_erase (mem_filter.mp (mem_inter.mp h).1).1
  rw [ffw_charge, ffw_charge]
  apply sum_subset sub
  intro q qm miss
  exact Nat.factorization_eq_zero_of_not_dvd fun dv => miss (lvd_visit D large eq keys qm dv)

theorem lvd_delete {w : ℕ → ℚ} (dis : Disjoint (lvdSkip b ∪ F) W)
    (unit : ∀ q ∈ K, 0 ≤ w q ∧ w q ≤ 1) :
    (∏ q ∈ (K \ lvdSkip b) \ F, w q) ≤ ∏ q ∈ W.filter (fun q => q ∈ K), w q := by
  have sub : W.filter (fun q => q ∈ K) ⊆ (K \ lvdSkip b) \ F := by
    intro q qm
    obtain ⟨wm, km⟩ := mem_filter.mp qm
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨km, fun m =>
        disjoint_left.mp dis (mem_union.mpr (Or.inl m)) wm⟩,
      fun m => disjoint_left.mp dis (mem_union.mpr (Or.inr m)) wm⟩
  exact prod_le_prod_of_subset_of_le_one sub
    (fun q h => (unit q (mem_sdiff.mp (mem_sdiff.mp h).1).1).1)
    (fun q h _ => (unit q (mem_sdiff.mp (mem_sdiff.mp h).1).1).2)

/-- A single choice of terminals satisfies the charge bounds and the
outside price comparison for any verified table of discounts. -/
theorem lvd_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) ≤ 12)
    (ha : b = true ↔ n.factorization 11 = 2) (keys : {43,373} ⊆ V) :
    let T := sourceForest n S 2
    let m := kdnM n S
    let r := csmRatio m (aubOdd S T)
    let F := arn_terminals (anchorForest n S) ∩ V
    Disjoint F (kdnOutside n S b) ∧
    Disjoint (lvdSkip b) (anchorForest n S ∪ kdnOutside n S b) ∧
    (∀ s : ℕ, charge F s ≤ charge T s) ∧
    (b = true → charge F 11 = charge T 11) ∧
    arnRatio (anchorForest n S) ≤ r * (1+1/2^30) ∧
    ∃ L, hthChosen n S 11 23 L ∧ chrClosed n S (csmW n S b L) ∧
      (∑ q ∈ csmW n S b L, branchCost q) + (if b then 22 else 16) ≤ m ∧
      ∀ (a : ℚ) (K : Finset ℕ) (w : ℕ → ℚ), 1 ≤ a →
        (∀ q ∈ K, 0 ≤ w q ∧ w q ≤ 1) →
        (∏ q ∈ (csmW n S b L).filter (fun q => q ∈ K), w q) ≤
          a^(∑ q ∈ csmW n S b L, branchCost q) * arnRatio (csmW n S b L) →
        a^(if b then 22 else 16) *
            (hthTail 11 23 * cinPair b * (r * ∏ q ∈ (K \ lvdSkip b) \ F, w q)) ≤
          a^m * csmU b := by
  intro T m r F
  have hb := kdn_branch D large shape (cost.trans (by decide : 12 ≤ 22)) ha
  have skip := lvd_skip D large ha hb
  have inside : F ⊆ anchorForest n S := inter_subset_left.trans (filter_subset _ _)
  have sep : Disjoint F (kdnOutside n S b) := disjoint_left.mpr fun _ h g =>
    disjoint_left.mp (lvd_disjoint n S b) (inside h) g
  obtain ⟨L, sel, C, _, budget, binary, price⟩ := lvd_outside D large shape cost ha
  refine ⟨sep, skip, ?_, fun on => lvd_charge D large (ha.mp on) keys,
    binary, L, sel, C, budget, ?_⟩
  · intro s
    rw [ffw_charge, ffw_charge]
    exact sum_le_sum_of_subset (fun _ h => mem_of_mem_erase (inside h))
  intro a K w rate unit bound
  have sub : csmW n S b L ⊆ kdnOutside n S b := by rw [lvd_split]; exact sdiff_subset
  have dis : Disjoint (lvdSkip b ∪ F) (csmW n S b L) := by
    apply disjoint_left.mpr
    intro q qm wm
    rcases mem_union.mp qm with sk|fm
    · exact disjoint_left.mp skip sk (mem_union.mpr (Or.inr (sub wm)))
    exact disjoint_left.mp sep fm (sub wm)
  exact price a _ rate ((lvd_delete dis unit).trans bound)

#print axioms lvd_hit
#print axioms lvd_skip
#print axioms lvd_visit
#print axioms lvd_charge
#print axioms lvd_delete
#print axioms lvd_complete

end FiveSeedForest
