import Trifolium53APart04

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

theorem trfA_root : trfAPart [] = true :=
  (trfA_join trfA_bin_00.2.2.2.2.2.2.2.2.2.2 (trfA_join trfA_bin_00.2.2.2.2.2.2.2.2.2.1 (trfA_join trfA_bin_00.2.2.2.2.2.2.2.2.1 (trfA_join trfA_bin_00.2.2.2.2.2.2.2.1 (trfA_join trfA_bin_00.2.2.2.2.2.2.1 (trfA_join trfA_bin_00.2.2.2.2.2.1 (trfA_join trfA_bin_00.2.2.2.2.1 (trfA_join trfA_bin_02.2.2.2.1 (trfA_join (trfA_join trfA_bin_00.2.2.2.1 (trfA_join trfA_bin_02.2.2.2.2.2.1 (trfA_join trfA_bin_02.2.2.2.2.2.2.2.2 (trfA_join trfA_bin_01.2.1 (trfA_join trfA_bin_02.2.2.2.2.2.2.1 (trfA_join trfA_bin_01.2.2.2.2 (trfA_join trfA_bin_03.2 trfA_bin_02.1))))))) (trfA_join (trfA_join trfA_bin_01.2.2.2.1 (trfA_join trfA_bin_02.2.2.2.2.2.2.2.1 (trfA_join trfA_bin_04.1 (trfA_join trfA_bin_02.2.2.2.2.1 (trfA_join trfA_bin_01.2.2.1 (trfA_join trfA_bin_00.1 (trfA_join (trfA_join (trfA_join trfA_bin_02.2.1 (trfA_join trfA_bin_00.2.1 (trfA_join trfA_bin_01.1 trfA_bin_04.2))) trfA_bin_03.1) trfA_bin_02.2.2.1))))))) trfA_bin_00.2.2.1))))))))))

theorem trf_test_A : tmxCheck false trfA = true :=
  tmx_root (b := false) (z := trfA) trfA_same trfA_root


variable {n p : ℕ} {S : Finset ℕ}

/-- Each missing prime would give a disjoint enlarged mask. -/
theorem trf_force (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    trfBase ⊆ kdnOutside n S false := by
  have ne := trx_high D large cost at60
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  obtain ⟨vector, _, dis⟩ := tlx_select D large cost at60 ha
  change Disjoint tlxU.toFinset (kdnOutside n S false) at dis
  intro q qm
  by_contra miss
  have pick : q :: tlxU ∈ trfA.2 :=
    List.mem_map.mpr ⟨q, List.mem_toFinset.mp qm, rfl⟩
  have sep : Disjoint (q :: tlxU).toFinset (kdnOutside n S false) := by
    rw [List.toFinset_cons]
    apply disjoint_left.mpr
    intro r rm outside
    rcases mem_insert.mp rm with same | listed
    · exact miss (same ▸ outside)
    exact disjoint_left.mp dis listed outside
  have valid : stxReady false (chvVector (sourceForest n S 2) 53,trfA.2) := by
    rw [vector]
    exact trf_ready
  have pass : stxCheck pnxFermat 6 false (chvVector (sourceForest n S 2) 53) trfA.2 = true := by
    rw [vector]
    exact trf_test_A
  exact stx_reject (n := n) (S := S) (b := false) (A := q :: tlxU) (M := trfA.2)
    (more := pnxFermat) (f := 6) D large cost ha pick sep valid pnx_pass pass

theorem trf_catalogue (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    myxCover (nrxPrefix (kdnOutside n S false) 22000) (stxCatalogue false [tlxU]) := by
  have ne := trx_high D large cost at60
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  have shape := (scl_equality D large cost).1
  have hb := kdn_branch D large shape (cost.le.trans (by decide : 13 ≤ 22)) ha
  have dis : Disjoint tlxU.toFinset (kdnOutside n S false) :=
    (tlx_select D large cost at60 ha).2.2
  exact stx_filter (stx_full D shape ha hb) (A := tlxU) (by simp)
    (dis.mono_right (filter_subset _ _)) (fun _ _ on => (Bool.false_ne_true on).elim) trf_filter

/-- The first ten entries are known exactly. Below 9600 just thirteen
other primes remain possible in the outside forest. -/
theorem trf_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    let O := kdnOutside n S false
    nrxPrefix O 2887 = trfBase ∧ nrxPrefix (O \ trfBase) 9600 ⊆ trfNext := by
  intro O
  have cover := trf_catalogue D large cost at60
  constructor
  · apply Subset.antisymm
    · intro q qm
      obtain ⟨m, small⟩ := mem_filter.mp qm
      obtain ⟨L, row, _⟩ := cover q (mem_filter.mpr ⟨m, by omega⟩)
      exact trf_rows _ row small
    intro q qm
    exact mem_filter.mpr ⟨trf_force D large cost at60 qm, trf_size.2 q qm⟩
  intro q qm
  obtain ⟨m, small⟩ := mem_filter.mp qm
  obtain ⟨inside, miss⟩ := mem_sdiff.mp m
  obtain ⟨L, row, _⟩ := cover q (mem_filter.mpr ⟨inside, by omega⟩)
  exact trf_next _ row small miss

theorem trf_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (missing : ¬trfBase ⊆ kdnOutside n S false) : 61 ≤ kdnM n S := by
  have lower := thl_complete D large cost
  have ne : kdnM n S ≠ 60 := fun at60 => missing (trf_force D large cost at60)
  omega

#print axioms trfA_root
#print axioms trf_test_A
#print axioms trf_force
#print axioms trf_catalogue
#print axioms trf_complete
#print axioms trf_raise

end FiveSeedForest
