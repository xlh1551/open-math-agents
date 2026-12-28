import Senna53F

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

def snnBlocks : List (ℕ × ℕ) := [
  (784,799), (800,801), (802,812), (813,813), (814,814),
  (815,816), (817,826), (827,828), (829,840), (841,841),
  (842,842), (843,843), (844,854), (855,855), (856,896),
  (897,995), (996,1009), (1010,1011), (1012,1022), (1023,1023),
  (1024,1025), (1026,1050), (1051,1189), (1190,1193), (1194,1219),
  (1220,1234), (1235,1400), (1401,1581), (1582,1941), (1942,2301),
  (2302,2548)]

theorem snn_tests : ∀ z ∈ snnBlocks, sdqBatch false (sgoRows false) z.1 z.2 = true := by
  simp only [snnBlocks, List.forall_mem_cons]
  exact ⟨snn_00, snn_01, snn_02, snn_03, snn_04, snn_05, snn_06, snn_07,
      snn_08, snn_09, snn_10, snn_11, snn_12, snn_13, snn_14, snn_15,
      snn_16, snn_17, snn_18, snn_19, snn_20, snn_21, snn_22, snn_23,
      snn_24, snn_25, snn_26, snn_27, snn_28, snn_29, snn_30, by simp⟩

/-- The first charge is the leading digit of the index. Restrict that
digit while retaining the same row function as the full test. -/
def snnCover (a d : ℕ) (blocks : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ List.range 14, a ≤ p → p ≤ d →
    ∀ q ∈ List.range (14-p), ∀ r ∈ List.range (14-p-q),
      ∃ z ∈ blocks, z.1 ≤ 196*p+14*q+r ∧ 196*p+14*q+r ≤ z.2

instance snnCoverDec (a d : ℕ) (blocks : List (ℕ × ℕ)) : Decidable (snnCover a d blocks) := by
  unfold snnCover
  infer_instance

theorem snn_cover : snnCover 4 13 snnBlocks := by
  decide +kernel

theorem snn_pick {a d : ℕ} {blocks : List (ℕ × ℕ)}
    (cover : snnCover a d blocks)
    (tests : ∀ z ∈ blocks, sdqBatch false (sgoRows false) z.1 z.2 = true) :
    ∀ h G P, sdqRoot false P G h → a ≤ h.1 → h.1 ≤ d →
      ∃ A ∈ sgoRows false h, A.toFinset ⊆ P := by
  rintro ⟨p,q,r,s,t⟩ G P root lo hi
  have cost := root.1
  simp only [fmtTotal] at cost
  have hp : p ∈ List.range 14 := List.mem_range.mpr (by omega)
  have hq : q ∈ List.range (14-p) := List.mem_range.mpr (by omega)
  have hr : r ∈ List.range (14-p-q) := List.mem_range.mpr (by omega)
  obtain ⟨z,hit,left,right⟩ := cover p hp lo hi q hq r hr
  exact sdq_start (sdq_batch (tests z hit) left right root.1) root

theorem snn_band {n a d : ℕ} {S : Finset ℕ} {blocks : List (ℕ × ℕ)}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (ne : n.factorization 11 ≠ 2)
    (cover : snnCover a d blocks)
    (tests : ∀ z ∈ blocks, sdqBatch false (sgoRows false) z.1 z.2 = true)
    (lo : a ≤ charge (sourceForest n S 2) 11) (hi : charge (sourceForest n S 2) 11 ≤ d) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ sgoHighGroups ∧ ∃ A ∈ M, A.toFinset ⊆ lotChosen n S ∧
      Disjoint A.toFinset (kdnOutside n S false) := by
  intro h
  have shape := (scl_equality D large cost).1
  have ha : false = true ↔ n.factorization 11 = 2 := by simp [ne]
  obtain ⟨sep,G,root⟩ := sdq_root D large shape cost ha
  obtain ⟨A,mem,sub⟩ := snn_pick cover tests h G _ root lo hi
  obtain ⟨M,hit,pick⟩ := sgo_group mem
  exact ⟨M, hit, A, pick, sub, disjoint_left.mpr (fun _ m => disjoint_left.mp sep (sub m))⟩

#print axioms snn_tests
#print axioms snn_cover
#print axioms snn_pick
#print axioms snn_band

end FiveSeedForest
