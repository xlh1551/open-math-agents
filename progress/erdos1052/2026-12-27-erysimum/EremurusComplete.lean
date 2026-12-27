import EremurusCompare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

open ErmMode

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

variable {n : ℕ} {S W : Finset ℕ} {m : ErmMode}

theorem erm_card (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (C : chrClosed n S W) (away : ermPair m = true → 31 ∉ W)
    (fixed : ermFixed m ⊆ W)
    (upper : cinPair (ermPair m) * arnRatio W ≤ elcU (ermLow m)) :
    ermNeed m ≤ (ermVerts m ∩ W).card := by
  have dp : 0 ≤ ermD m := by unfold ermD; positivity
  have lp : 0 ≤ ermL m := by unfold ermL; positivity
  have bp (x : ℕ) : 0 ≤ ermPen m x := by unfold ermPen; positivity
  have cover : ∀ x ∈ ermVerts m, x ∈ W ∨ x ∈ ermKeys m ∨ x ∈ (ermVerts m).image (ermParent m) :=
    fun x h => (erm_cover_test m x h).imp (fun hx => fixed hx) id
  have hit := erm_terminal_bound D large e ha C away upper
  have cmp := erm_gain (B := ermAlt m) D C dp bp cover (erm_cap_test m)
    (fun x h => erm_key_test m x (mem_sdiff.mp h).1)
    (fun q h hn _ => erm_edge_test m q h hn)
    (fun q h _ miss qm r rm k eq least => erm_limit m D C h qm miss rm eq least) hit
  by_contra bad
  have small : (ermVerts m ∩ W).card ≤ ermNeed m - 1 := by omega
  have le : ((ermVerts m ∩ W).card : ℚ) ≤ ((ermNeed m - 1 : ℕ):ℚ) := by exact_mod_cast small
  exact (erm_num m).not_ge ((mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le lp) _) dp).trans cmp)

noncomputable def ermSmall (n : ℕ) (S : Finset ℕ) :=
  (clvU n S).filter fun q => q ≤ 24547

theorem erm_mode (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (e : S = ermLabels m) (ha : ermLow m = true ↔ n.factorization 11 = 2)
    (hb : ermPair m = true ↔ ¬4 ∣ n.factorization 11) :
    ermNeed m + (clvDrop (ermPair m)).card ≤ (ermSmall n S).card := by
  let W := clvV n S (ermPair m)
  have fixed := clv_forced D large
  have sub : ermFixed m ⊆ W := by
    intro x xm
    obtain ⟨h,a⟩ := mem_sdiff.mp xm
    exact mem_sdiff.mpr ⟨fixed h,a⟩
  have away : ermPair m = true → 31 ∉ W := by
    intro on h
    exact (mem_sdiff.mp h).2 (by rw [on]; decide)
  obtain ⟨C, split⟩ := eld_split D hb
  have upper : cinPair (ermPair m) * arnRatio W ≤ elcU (ermLow m) :=
    split.ge.trans (eld_upper D large ha)
  have bound := erm_card D large e ha C away sub upper
  have small : (ermVerts m ∩ W) ∪ clvDrop (ermPair m) ⊆ ermSmall n S := by
    intro x xm
    rcases mem_union.mp xm with h|h
    · obtain ⟨vx,wx⟩ := mem_inter.mp h
      exact mem_filter.mpr ⟨C.1 wx, erm_size m x vx⟩
    have hs : clvDrop (ermPair m) ⊆ clvForced := by cases m <;> decide
    have size : ∀ q ∈ clvDrop (ermPair m), q ≤ 24547 := by cases m <;> decide
    exact mem_filter.mpr ⟨fixed (hs h), size x h⟩
  have dis : Disjoint (ermVerts m ∩ W) (clvDrop (ermPair m)) :=
    disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2
  have count := card_le_card small
  rw [card_union_of_disjoint dis] at count
  exact (Nat.add_le_add_right bound _).trans count

/-- Count ordinary odd prime divisors, excluding 3 and the five repeated primes. -/
theorem erm_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n) :
    35 ≤ (ermSmall n S).card := by
  have go (m : ErmMode) (e : S = ermLabels m)
      (a : ermLow m = true ↔ n.factorization 11 = 2)
      (b : ermPair m = true ↔ ¬4 ∣ n.factorization 11) : 35 ≤ (ermSmall n S).card :=
    (show 35 ≤ ermNeed m + (clvDrop (ermPair m)).card by cases m <;> decide).trans
      (erm_mode D large e a b)
  rcases D.shape with e|e
  · have four := elc_four D large e
    exact go fortyOne e (by simp [ermLow]; omega) (by simp [ermPair,four])
  by_cases two : n.factorization 11 = 2
  · exact go low e (by simp [ermLow,two]) (by rw [two]; decide)
  by_cases four : 4 ∣ n.factorization 11
  · exact go high e (by simp [ermLow,two]) (by simp [ermPair,four])
  exact go middle e (by simp [ermLow,two]) (by simp [ermPair,four])

#print axioms erm_card
#print axioms erm_mode
#print axioms erm_complete

end FiveSeedForest
