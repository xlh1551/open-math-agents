import Tilia53SPart06

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem tlxR_root : tlxRPart [] = true :=
  (tlxR_join tlxR_bin_02.2.2 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_01.2.2.2.2.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_00.2.2.2.2.2.2.1 (tlxR_join tlxR_bin_05.2.2 (tlxR_join tlxR_bin_00.2.2.2.1 (tlxR_join tlxR_bin_00.2.1 (tlxR_join tlxR_bin_00.2.2.1 (tlxR_join (tlxR_join (tlxR_join tlxR_bin_02.1 (tlxR_join tlxR_bin_05.1 (tlxR_join (tlxR_join (tlxR_join tlxR_bin_06 (tlxR_join tlxR_bin_04.2 (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join tlxR_bin_01.1 tlxR_bin_02.2.1) tlxR_bin_01.2.2.2.2.2.2.2.2.2.1) (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join (tlxR_join tlxR_bin_00.1 tlxR_bin_04.1) tlxR_bin_03.1) tlxR_bin_01.2.2.2.2.2.2.2.2.1) tlxR_bin_01.2.2.2.2.2.2.2.1) tlxR_bin_01.2.2.2.2.2.2.1) tlxR_bin_01.2.2.2.2.2.1)) tlxR_bin_01.2.2.1) tlxR_bin_03.2.2) tlxR_bin_00.2.2.2.2.1) tlxR_bin_01.2.2.2.2.1) tlxR_bin_01.2.1) tlxR_bin_01.2.2.2.1))) tlxR_bin_00.2.2.2.2.2.2.2) tlxR_bin_05.2.1))) tlxR_bin_00.2.2.2.2.2.1) tlxR_bin_03.2.1)))))))))))))))

theorem tlx_test_R : tmxCheck true tlxR = true :=
  tmx_root (b := true) (z := tlxR) tlxR_same tlxR_root

theorem tlxS_root : tlxSPart [] = true :=
  (tlxS_join tlxS_bin_01.2.2.2.2.2 (tlxS_join tlxS_bin_01.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_00.2.2.2.2.2.2.2.2.2.2.1 (tlxS_join tlxS_bin_01.2.1 (tlxS_join tlxS_bin_00.2.1 (tlxS_join (tlxS_join tlxS_bin_00.1 (tlxS_join (tlxS_join tlxS_bin_02.1 (tlxS_join tlxS_bin_04.1 (tlxS_join (tlxS_join (tlxS_join tlxS_bin_05.2.1 (tlxS_join (tlxS_join (tlxS_join (tlxS_join (tlxS_join tlxS_bin_05.1 (tlxS_join (tlxS_join (tlxS_join (tlxS_join tlxS_bin_04.2 (tlxS_join (tlxS_join tlxS_bin_01.1 tlxS_bin_02.2) tlxS_bin_00.2.2.2.2.2.2.2.2.2.1)) tlxS_bin_00.2.2.2.1) tlxS_bin_03.2) tlxS_bin_00.2.2.1)) tlxS_bin_00.2.2.2.2.2.2.2.2.1) tlxS_bin_01.2.2.2.1) tlxS_bin_00.2.2.2.2.2.2.2.1) tlxS_bin_00.2.2.2.2.2.2.1)) tlxS_bin_00.2.2.2.2.2.1) (tlxS_join (tlxS_join tlxS_bin_06 tlxS_bin_03.1) tlxS_bin_00.2.2.2.2.1)))) tlxS_bin_01.2.2.1)) tlxS_bin_05.2.2)))))))))))))

theorem tlx_test_S : tmxCheck true tlxS = true :=
  tmx_root (b := true) (z := tlxS) tlxS_same tlxS_root


theorem tlx_test (b : Bool) : ∀ z ∈ tlxCases b, tmxCheck b z = true := by
  cases b
  · simp [tlxCases]
  change ∀ z ∈ [tlxR,tlxS], tmxCheck true z = true
  simp only [List.forall_mem_cons]
  exact ⟨tlx_test_R, tlx_test_S, by simp⟩

variable {n : ℕ} {S : Finset ℕ} {b : Bool}

/-- Save the unique surviving mask together with its original vector. -/
theorem tlx_select (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (ha : b = true ↔ n.factorization 11 = 2) :
    chvVector (sourceForest n S 2) 53 = (tmxKeep b).1 ∧
    (tlxMask b).toFinset ⊆ lotChosen n S ∧
    Disjoint (tlxMask b).toFinset (kdnOutside n S b) := by
  obtain ⟨vector, A, pick, _, sub, dis⟩ := tmx_select D large cost at60 ha
  rcases tlx_rows b A pick with eq | found
  · subst A
    exact ⟨vector, sub, dis⟩
  rw [←vector] at found
  exact (tmx_reject (A := A) D large cost ha dis (tlxCases b)
    (tlx_ready b) (tlx_test b) found).elim

/-- An upper bound on the actual selected set requires a separate
argument for keys omitted from the retained mask. -/
theorem tlx_upper (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60)
    (ha : b = true ↔ n.factorization 11 = 2) :
    lotChosen n S ⊆ tlxLimit b := by
  obtain ⟨vector, sub, _⟩ := tlx_select D large cost at60 ha
  have shape := (scl_equality D large cost).1
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have pool := lot_avail (lvd_skip D large ha hb)
  intro p pm
  by_contra absent
  have extra : insert p (tlxMask b).toFinset ⊆ lotChosen n S := insert_subset pm sub
  have added : (p :: tlxMask b).toFinset ⊆ lotChosen n S := by
    rw [List.toFinset_cons]
    exact extra
  have ok := teu_mask D large shape added
  rw [vector] at ok
  obtain ⟨s, sm, dv⟩ := tlx_extra b p (pool pm) absent ok
  have prime := ((D.repeated s).mp (by rwa [shape])).1
  have inc : insert p (tlxMask b).toFinset ⊆ sourceForest n S 2 :=
    fun _ m => mem_of_mem_erase (lot_inside n S (extra m))
  have pos : 0 < ∏ q ∈ sourceForest n S 2, (q+1) :=
    prod_pos (fun q _ => Nat.succ_pos q)
  have bad : fmtGet (tmxKeep b).1 s + 1 ≤ charge (sourceForest n S 2) s :=
    (prime.pow_dvd_iff_le_factorization pos.ne').mp
      (dv.trans (prod_dvd_prod_of_subset _ _ (fun q : ℕ => q+1) inc))
  rw [←vector, fmt_get _ sm] at bad
  exact (Nat.lt_irrefl _ bad)

/-- The low mask is exact. The high mask can have just one extra key. -/
theorem tlx_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    let F := lotChosen n S
    {7,37,127,157,211,271,607,1087,2311,8191} ⊆ F ∧
    (n.factorization 11 = 2 → F = tlxT.toFinset) ∧
    (n.factorization 11 ≠ 2 → F = tlxU.toFinset ∨ F = insert 13567 tlxU.toFinset) := by
  intro F
  have bounds (a : Bool) (ha : a = true ↔ n.factorization 11 = 2) :
      (tlxMask a).toFinset ⊆ F ∧ F ⊆ tlxLimit a :=
    ⟨(tlx_select D large cost at60 ha).2.1, tlx_upper D large cost at60 ha⟩
  refine ⟨?_, ?_, ?_⟩
  · let a := decide (n.factorization 11 = 2)
    exact (tlx_keys a).trans (bounds a (by simp [a])).1
  · intro eq
    obtain ⟨sub, up⟩ := bounds true (by simp [eq])
    exact Subset.antisymm up sub
  intro ne
  obtain ⟨sub, up⟩ := bounds false (by simp [ne])
  change F ⊆ insert 13567 tlxU.toFinset at up
  by_cases mem : 13567 ∈ F
  · exact Or.inr (Subset.antisymm up (insert_subset mem sub))
  refine Or.inl (Subset.antisymm ?_ sub)
  intro q qm
  rcases mem_insert.mp (up qm) with eq | hit
  · exact (mem (eq ▸ qm)).elim
  exact hit

#print axioms tlxR_root
#print axioms tlx_test_R
#print axioms tlxS_root
#print axioms tlx_test_S
#print axioms tlx_test
#print axioms tlx_select
#print axioms tlx_upper
#print axioms tlx_complete

end FiveSeedForest
