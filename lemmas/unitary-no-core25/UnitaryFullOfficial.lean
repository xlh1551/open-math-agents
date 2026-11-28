import UnitaryLiveReduction
import UnitaryFullResult
import UnitaryFiveLeaf
namespace UnitaryEventResult
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R2 (divisibility core25_data force_pair)
/-- Under the excluded-residue hypotheses the exponent is a positive multiple of 2^19.
The joint-case certificate rules out every such unitary perfect number. -/
theorem bounded : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn hs he h43 h4 hR _
  obtain ⟨hP, h5, E⟩ := setup hn hs
  rw [he] at E
  have hd := divisibility h4 hR
  obtain ⟨h3, hbig, h13, h7⟩ := core25_data hP E hd (by omega)
  obtain ⟨h19, h79⟩ := force_pair UnitaryFiveLeaf.ledger hP h5 E hd h43
  have hm : 64 ≤ padicValNat 2 n := by
    have : 2^19 ≤ padicValNat 2 n := Nat.le_of_dvd (by omega) hd
    omega
  exfalso
  apply UnitaryJoint.Full.impossible (UnitaryJoint.context_of_balance hP E h5 hm hbig) h5
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
end UnitaryEventResult

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 :=
  UnitaryEventResult.bounded
example : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := _root_.OMA.solution
#print axioms OMA.solution
