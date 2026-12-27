import DiasciaRows

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

theorem dia_table (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let v := chvVector (sourceForest n S 2) 53
    ∃ L, cypdRoots n S b L ∧
      (v, ctoFree n S b L ∩ {7,31,127}, cypKeys n S b ∩ cytFlags b) ∈ diaRows b := by
  intro v
  obtain ⟨shape, ha⟩ := cyt_cases D large cost hb
  obtain ⟨L, roots, hit⟩ := cyt_table D large cost hb
  refine ⟨L, roots, List.mem_filter.mpr ⟨hit, ?_⟩⟩
  exact decide_eq_true (dgt_tests D large ha hb shape roots rfl (dia_flags b))

theorem dia_keys (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    let E := cypKeys n S b ∩ cytFlags b
    5 ≤ E.card ∧ E.card ≤ 9 ∧ 1 ≤ charge T 19 ∧
      (b = true → charge T 79 ≤ 5) ∧
      (b = false → 2 ≤ charge T 19 ∧ charge T 19 ≤ 3 ∧ 1 ≤ charge T 53) := by
  obtain ⟨_, _, hit⟩ := dia_table D large cost hb
  exact (dia_check b _ hit).2

/-- No tracked free terminal remains outside the binary forest, with
31 excluded from the tracking when the exceptional pair is present. -/
theorem dia_chain (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) :
    let T := sourceForest n S 2
    {7,13,103,127} ⊆ T ∧ (b = false → ({31,61} : Finset ℕ) ⊆ T) := by
  intro T
  obtain ⟨L, roots, hit⟩ := dia_table D large cost hb
  have empty : ctoFree n S b L ∩ {7,31,127} = ∅ := (dia_check b _ hit).1
  let W := csmW n S b L
  have closed := cyp_closed D hb roots.1
  have free (p : ℕ) (pm : p ∈ ({7,31,127} : Finset ℕ)) : p ∉ W := by
    intro inside
    have leaf : p ∈ ctoFree n S b L := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨inside, ?_⟩, ?_⟩
      · intro q qm dv
        have res := (crl_plain D (csm_mem qm).1 (csm_mem qm).2.1).2.2
        have gt := (crl_plain D (csm_mem qm).1 (csm_mem qm).2.1).2.1.one_lt
        have cert : ∀ z ∈ ({7,31,127} : Finset ℕ), ∀ y ∈ Finset.range 129,
            1 < y → y % 6 = 1 → ¬ y ∣ z+1 := by decide +kernel
        have lim : p ≤ 127 := (show ∀ z ∈ ({7,31,127} : Finset ℕ), z ≤ 127 by decide) _ pm
        have le := Nat.le_of_dvd (Nat.succ_pos p) dv
        exact cert p pm q (mem_range.mpr (by omega)) gt res dv
      · rw [(cyt_cases D large cost hb).1]
        simp only [mem_insert, mem_singleton] at pm
        rcases pm with rfl|rfl|rfl <;> decide
    have both := mem_inter.mpr (show p ∈ ctoFree n S b L ∧ p ∈ ({7,31,127} : Finset ℕ) from ⟨leaf,pm⟩)
    rw [empty] at both
    exact (notMem_empty _ both)
  have forced := clv_forced D large
  have x7 : 7 ∉ W := free 7 (by decide)
  have x13 : 13 ∉ W := fun h => x7 (closed.2 _ h 7 (forced (by decide)) (by decide))
  have x103 : 103 ∉ W := fun h => x13 (closed.2 _ h 13 (forced (by decide)) (by decide))
  have x31 : 31 ∉ W := free 31 (by decide)
  have x61 : 61 ∉ W := fun h => x31 (closed.2 _ h 31 (forced (by decide)) (by decide))
  have locate (q : ℕ) (qm : q ∈ clvForced) (keep : q ∉ clvDrop b) (miss : q ∉ W) : q ∈ T := by
    obtain ⟨pn, ne, ns⟩ := mem_filter.mp (mem_of_mem_erase (forced qm))
    have sm : q < 2^18 := (show ∀ p ∈ clvForced, p < 2^18 by decide) _ qm
    have low : q ∉ L := fun h => sm.not_ge (roots.2 _ h)
    by_contra nt
    have out : q ∈ crdOutside n S :=
      mem_sdiff.mpr ⟨pn, fun h => (mem_insert.mp h).elim ne nt⟩
    exact miss (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨out, ns⟩, low⟩, keep⟩)
  constructor
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨locate 7 (by decide) (by cases b <;> decide) x7,
      locate 13 (by decide) (by cases b <;> decide) x13,
      locate 103 (by decide) (by cases b <;> decide) x103,
      locate 127 (by decide) (by cases b <;> decide) (free 127 (by decide))⟩
  intro off
  simp only [insert_subset_iff, singleton_subset_iff]
  exact ⟨locate 31 (by decide) (by rw [off]; decide) x31,
    locate 61 (by decide) (by rw [off]; decide) x61⟩

theorem dia_extra (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 11)
    (hb : b = true ↔ ¬4 ∣ n.factorization 11) {L : Finset ℕ}
    (roots : cypdRoots n S b L) :
    (if b then 5 else 4) ≤ ((csmW n S b L).filter fun q => 58000 ≤ q).card :=
  dgt_extra D large (cyt_cases D large cost hb).2 hb (cyt_cases D large cost hb).1 roots
    (cyt_window D large cost).2


#print axioms dia_table
#print axioms dia_keys
#print axioms dia_chain
#print axioms dia_extra

end FiveSeedForest
