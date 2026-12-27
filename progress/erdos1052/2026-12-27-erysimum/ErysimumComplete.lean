import ErysimumData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog ErmMode
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

variable {n : ℕ} {S W : Finset ℕ} {m : ErmMode}

theorem eys_binary (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (C : chrClosed n S W) (away : ermPair m = true → 31 ∉ W)
    (fixed : ermFixed m ⊆ W)
    (upper : cinPair (ermPair m) * arnRatio W ≤ elcU (ermLow m)) :
    eysNeed m ≤ ∑ x ∈ ermVerts m ∩ W, branchCost x := by
  have dp : 0 ≤ ermD m := by unfold ermD; positivity
  have lp : 0 ≤ eysL m := by unfold eysL; positivity
  have bp (x : ℕ) : 0 ≤ eysPen m x := by unfold eysPen; positivity
  have cover : ∀ x ∈ ermVerts m, x ∈ W ∨ x ∈ ermKeys m ∨ x ∈ (ermVerts m).image (ermParent m) :=
    fun x h => (erm_cover_test m x h).imp (fun hx => fixed hx) id
  have hit := erm_terminal_bound D large e ha C away upper
  have step : ∀ x ∈ ermVerts m,
      eysWgt m x + eysPen m (ermParent m x) ≤ eysPen m x :=
    fun _ _ => (sub_add_cancel _ _).le
  have cmp := eys_gain (B := ermAlt m) D C dp bp cover step
    (fun x h => eys_key m x (mem_sdiff.mp h).1)
    (fun q h hn _ => eys_edge m q h hn)
    (fun q h _ miss qm r rm k eq least => erm_limit m D C h qm miss rm eq least) hit
  by_contra bad
  have small : (∑ x ∈ ermVerts m ∩ W, branchCost x) ≤ eysNeed m - 1 := by omega
  have used : (∑ x ∈ ermVerts m ∩ W, eysWgt m x) ≤ ((eysNeed m - 1 : ℕ):ℚ)*eysL m := by
    calc
      _ ≤ ∑ x ∈ ermVerts m ∩ W, (branchCost x : ℚ) * eysL m := by
        apply sum_le_sum
        intro x xm
        obtain ⟨dv, le⟩ := eys_cap m x (mem_inter.mp xm).1
        have cost : ermPower x ≤ branchCost x :=
          (padicValNat_dvd_iff_le (Nat.succ_ne_zero x)).mp dv
        exact le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast cost) lp)
      _ ≤ _ := by
        rw [← sum_mul, ← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast small) lp
  exact (eys_num m).not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub_left used _) dp).trans cmp)

def eysReserve : ErmMode → ℕ
  | fortyOne => 102
  | low => 87
  | middle => 135
  | high => 96

def eysList (m : ErmMode) := ermVerts m ∪ clvDrop (ermPair m)

/-- Charge the two removed primes exactly once, and retain the full
valuation at every ordinary prime outside the price table. -/
theorem eys_mode (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (hb : ermPair m = true ↔ ¬4 ∣ n.factorization 11) :
    eysReserve m + (∑ q ∈ clvU n S \ eysList m, branchCost q) ≤ padicValNat 2 n := by
  let W := clvV n S (ermPair m)
  let E := (ermVerts m ∩ W) ∪ clvDrop (ermPair m)
  have forced := clv_forced D large
  have fixed : ermFixed m ⊆ W := by
    intro x xm
    obtain ⟨h, a⟩ := mem_sdiff.mp xm
    exact mem_sdiff.mpr ⟨forced h, a⟩
  have away : ermPair m = true → 31 ∉ W := by
    intro on h
    exact (mem_sdiff.mp h).2 (by rw [on]; decide)
  obtain ⟨C, split⟩ := eld_split D hb
  have upper : cinPair (ermPair m) * arnRatio W ≤ elcU (ermLow m) :=
    split.ge.trans (eld_upper D large ha)
  have bound := eys_binary D large e ha C away fixed upper
  have drop : clvDrop (ermPair m) ⊆ clvForced := by cases m <;> decide
  have sub : E ⊆ clvU n S := union_subset (inter_subset_right.trans C.1) (drop.trans forced)
  have dis : Disjoint (ermVerts m ∩ W) (clvDrop (ermPair m)) :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2
  have pay : (∑ q ∈ clvDrop (ermPair m), ermPower q) ≤
      ∑ q ∈ clvDrop (ermPair m), branchCost q := by
    have ok : ∀ q ∈ clvDrop (ermPair m), 2^ermPower q ∣ q+1 := by cases m <;> decide
    exact sum_le_sum fun q qm => (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).mp (ok q qm)
  have num : eysReserve m = 6 + eysNeed m + ∑ q ∈ clvDrop (ermPair m), ermPower q := by
    cases m <;> decide
  have tail : (∑ q ∈ clvU n S \ eysList m, branchCost q) ≤
      ∑ q ∈ clvU n S \ E, branchCost q := by
    apply sum_le_sum_of_subset
    intro q h
    obtain ⟨here, out⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨here, fun hit => out (union_subset_union inter_subset_left Subset.rfl hit)⟩
  have total := erm_total_cost D
  rw [←sum_sdiff sub, show (∑ q ∈ E, branchCost q) =
      (∑ q ∈ ermVerts m ∩ W, branchCost q) + ∑ q ∈ clvDrop (ermPair m), branchCost q
        from sum_union dis] at total
  change eysNeed m ≤ ∑ q ∈ ermVerts m ∩ W, branchCost q at bound
  omega

theorem eys_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    87 + (∑ q ∈ clvU n S \ ermSmall n S, branchCost q) ≤ padicValNat 2 n := by
  have go (m : ErmMode) (e : S = ermLabels m)
      (a : ermLow m = true ↔ n.factorization 11 = 2)
      (b : ermPair m = true ↔ ¬4 ∣ n.factorization 11) :
      87 + (∑ q ∈ clvU n S \ ermSmall n S, branchCost q) ≤ padicValNat 2 n := by
    apply le_trans _ (eys_mode D large e a b)
    apply Nat.add_le_add (by cases m <;> decide)
    apply sum_le_sum_of_subset
    intro q h
    obtain ⟨here, out⟩ := mem_sdiff.mp h
    refine mem_sdiff.mpr ⟨here, fun hit => out (mem_filter.mpr ⟨here, ?_⟩)⟩
    rcases mem_union.mp hit with vx|dx
    · exact erm_size m q vx
    exact (show ∀ x ∈ clvDrop (ermPair m), x ≤ 24547 by cases m <;> decide) q dx
  rcases D.shape with e|e
  · have four := elc_four D large e
    exact go fortyOne e (by simp [ermLow]; omega) (by simp [ermPair,four])
  by_cases two : n.factorization 11 = 2
  · exact go low e (by simp [ermLow,two]) (by rw [two]; decide)
  by_cases four : 4 ∣ n.factorization 11
  · exact go high e (by simp [ermLow,two]) (by simp [ermPair,four])
  exact go middle e (by simp [ermLow,two]) (by simp [ermPair,four])

#print axioms eys_binary
#print axioms eys_mode
#print axioms eys_complete

end FiveSeedForest
