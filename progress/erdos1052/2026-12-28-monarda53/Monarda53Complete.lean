import Monarda53K

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

def mnxLow : List (ℕ × ℕ) := [
  (0,39), (40,65), (66,184), (185,200), (201,213), (214,236),
  (237,351), (352,378), (379,392), (393,521), (522,560), (561,714),
  (715,898), (899,1351), (1352,1858), (1859,2028)]

theorem mnx_low : ∀ z ∈ mnxLow, mmxBatch true z.1 z.2 = true := by
  simp only [mnxLow, List.forall_mem_cons]
  exact ⟨mnx_00, mnx_01, mnx_02, mnx_03, mnx_04, mnx_05, mnx_06, mnx_07,
      mnx_08, mnx_09, mnx_10, mnx_11, mnx_12, mnx_13, mnx_14, mnx_15, by simp⟩

def mnxHigh : List (ℕ × ℕ) := [
  (0,17), (18,28), (29,39), (40,44), (45,54), (55,57),
  (58,78), (79,94), (95,176), (177,185), (186,196), (197,198),
  (199,200), (201,209), (210,210), (211,212), (213,222), (223,224),
  (225,235), (236,236), (237,238), (239,260), (261,340), (341,352),
  (353,354), (355,364), (365,365), (366,366), (367,376), (377,378),
  (379,379), (380,380), (381,389), (390,391), (392,392), (393,393),
  (394,404), (405,417), (418,442), (443,521), (522,524), (525,534),
  (535,535), (536,536), (537,537), (538,547), (548,559), (560,560),
  (561,561), (562,572), (573,574), (575,677), (678,690), (691,702),
  (703,705), (706,715), (716,716), (717,717), (718,718), (719,755),
  (756,859), (860,871), (872,884), (885,898), (899,1039), (1040,1055),
  (1056,1366), (1367,1858), (1859,2028)]

theorem mnx_high : ∀ z ∈ mnxHigh, mmxBatch false z.1 z.2 = true := by
  simp only [mnxHigh, List.forall_mem_cons]
  exact ⟨mnx_16, mnx_17, mnx_18, mnx_19, mnx_20, mnx_21, mnx_22, mnx_23,
      mnx_24, mnx_25, mnx_26, mnx_27, mnx_28, mnx_29, mnx_30, mnx_31,
      mnx_32, mnx_33, mnx_34, mnx_35, mnx_36, mnx_37, mnx_38, mnx_39,
      mnx_40, mnx_41, mnx_42, mnx_43, mnx_44, mnx_45, mnx_46, mnx_47,
      mnx_48, mnx_49, mnx_50, mnx_51, mnx_52, mnx_53, mnx_54, mnx_55,
      mnx_56, mnx_57, mnx_58, mnx_59, mnx_60, mnx_61, mnx_62, mnx_63,
      mnx_64, mnx_65, mnx_66, mnx_67, mnx_68, mnx_69, mnx_70, mnx_71,
      mnx_72, mnx_73, mnx_74, mnx_75, mnx_76, mnx_77, mnx_78, mnx_79,
      mnx_80, mnx_81, mnx_82, mnx_83, mnx_84, by simp⟩

def mnxBlocks (b : Bool) := if b then mnxLow else mnxHigh

theorem mnx_cover (b : Bool) : mmxCover (mnxBlocks b) := by
  cases b <;> decide +kernel

theorem mnx_tests (b : Bool) : ∀ z ∈ mnxBlocks b, mmxBatch b z.1 z.2 = true := by
  cases b with
  | false => exact mnx_high
  | true => exact mnx_low

/-- Every admissible numerical selection contains a recorded mask
in the group indexed by the same branch and charge vector. -/
theorem mnx_classify {b : Bool} {h : ChvVector} {G E : Finset ℕ}
    (ok : mlwValid b h G E) :
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M, A.toFinset ⊆ G ∪ E := by
  obtain ⟨A, mem, sub⟩ := mmx_cover b (mnxBlocks b) (mnx_cover b) (mnx_tests b)
    h G (G ∪ E) (mrg_root ok)
  obtain ⟨M, hit, inside⟩ := mmx_group mem
  exact ⟨M, hit, A, inside, sub⟩

/-- In particular there is a mask disjoint from the entire outside
forest. The outside exclusion for each group remains a separate step. -/
theorem mnx_complete {n : ℕ} {S : Finset ℕ} {b : Bool}
    (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (shape : S = crlLabels 53) (cost : oddCost S (sourceForest n S 2) = 12)
    (ha : b = true ↔ n.factorization 11 = 2) :
    let h := chvVector (sourceForest n S 2) 53
    ∃ M, (h,M) ∈ mmxGroups b ∧ ∃ A ∈ M, Disjoint A.toFinset (kdnOutside n S b) :=
  mmx_complete D large shape cost ha (mnxBlocks b) (mnx_cover b) (mnx_tests b)

#print axioms mnx_low
#print axioms mnx_high
#print axioms mnx_cover
#print axioms mnx_tests
#print axioms mnx_classify
#print axioms mnx_complete

end FiveSeedForest
