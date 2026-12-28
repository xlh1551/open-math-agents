import Solidago53V

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 300000000
set_option maxRecDepth 16000

def sldxBand3 : List (ℕ × ℕ) := [
  (588,602), (603,604), (605,606), (607,617), (618,618),
  (619,620), (621,630), (631,631), (632,632), (633,633),
  (634,634), (635,635), (636,645), (646,646), (647,658),
  (659,660), (661,672), (673,673), (674,686), (687,783)]

theorem sldx_tests3 : ∀ z ∈ sldxBand3, sdqBatch false (sgoRows false) z.1 z.2 = true := by
  simp only [sldxBand3, List.forall_mem_cons]
  exact ⟨sldx_3_00, sldx_3_01, sldx_3_02, sldx_3_03, sldx_3_04, sldx_3_05,
    sldx_3_06, sldx_3_07, sldx_3_08, sldx_3_09, sldx_3_10, sldx_3_11,
    sldx_3_12, sldx_3_13, sldx_3_14, sldx_3_15, sldx_3_16, sldx_3_17,
    sldx_3_18, sldx_3_19, by simp⟩

def sldxBand2 : List (ℕ × ℕ) := [
  (392,406), (407,409), (410,420), (421,421), (422,422),
  (423,423), (424,424), (425,426), (427,434), (435,435),
  (436,436), (437,437), (438,448), (449,449), (450,450),
  (451,451), (452,452), (453,462), (463,463), (464,464),
  (465,465), (466,476), (477,478), (479,503), (504,587)]

theorem sldx_tests2 : ∀ z ∈ sldxBand2, sdqBatch false (sgoRows false) z.1 z.2 = true := by
  simp only [sldxBand2, List.forall_mem_cons]
  exact ⟨sldx_2_00, sldx_2_01, sldx_2_02, sldx_2_03, sldx_2_04, sldx_2_05,
    sldx_2_06, sldx_2_07, sldx_2_08, sldx_2_09, sldx_2_10, sldx_2_11,
    sldx_2_12, sldx_2_13, sldx_2_14, sldx_2_15, sldx_2_16, sldx_2_17,
    sldx_2_18, sldx_2_19, sldx_2_20, sldx_2_21, sldx_2_22, sldx_2_23,
    sldx_2_24, by simp⟩

def sldxBand1 : List (ℕ × ℕ) := [
  (196,211), (212,214), (215,224), (225,226), (227,227),
  (228,230), (231,239), (240,240), (241,241), (242,242),
  (243,251), (252,253), (254,254), (255,255), (256,256),
  (257,266), (267,268), (269,280), (281,282), (283,294),
  (295,296), (297,322), (323,391)]

theorem sldx_tests1 : ∀ z ∈ sldxBand1, sdqBatch false (sgoRows false) z.1 z.2 = true := by
  simp only [sldxBand1, List.forall_mem_cons]
  exact ⟨sldx_1_00, sldx_1_01, sldx_1_02, sldx_1_03, sldx_1_04, sldx_1_05,
    sldx_1_06, sldx_1_07, sldx_1_08, sldx_1_09, sldx_1_10, sldx_1_11,
    sldx_1_12, sldx_1_13, sldx_1_14, sldx_1_15, sldx_1_16, sldx_1_17,
    sldx_1_18, sldx_1_19, sldx_1_20, sldx_1_21, sldx_1_22, by simp⟩

def sldxBand0 : List (ℕ × ℕ) := [
  (0,17), (18,29), (30,32), (33,38), (39,45),
  (46,46), (47,47), (48,58), (59,70), (71,73),
  (74,75), (76,85), (86,87), (88,99), (100,195)]

theorem sldx_tests0 : ∀ z ∈ sldxBand0, sdqBatch false (sgoRows false) z.1 z.2 = true := by
  simp only [sldxBand0, List.forall_mem_cons]
  exact ⟨sldx_0_00, sldx_0_01, sldx_0_02, sldx_0_03, sldx_0_04, sldx_0_05,
    sldx_0_06, sldx_0_07, sldx_0_08, sldx_0_09, sldx_0_10, sldx_0_11,
    sldx_0_12, sldx_0_13, sldx_0_14, by simp⟩

/-- Reuse the verified tests for first charges four through thirteen. -/
def sldxBlocks : List (ℕ × ℕ) :=
  sldxBand3 ++ (sldxBand2 ++ (sldxBand1 ++ (sldxBand0 ++ snnBlocks)))

theorem sldx_cover : sdqCover sldxBlocks := by
  decide +kernel

theorem sldx_tests : ∀ z ∈ sldxBlocks, sdqBatch false (sgoRows false) z.1 z.2 = true := by
  intro z hz
  simp only [sldxBlocks, List.mem_append] at hz
  rcases hz with h|h|h|h|h
  · exact sldx_tests3 z h
  · exact sldx_tests2 z h
  · exact sldx_tests1 z h
  · exact sldx_tests0 z h
  exact snn_tests z h

#print axioms sldx_tests3
#print axioms sldx_tests2
#print axioms sldx_tests1
#print axioms sldx_tests0
#print axioms sldx_cover
#print axioms sldx_tests

end FiveSeedForest
