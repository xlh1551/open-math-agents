import FivePrice901SmallWeightsSound
import FivePrice901ClassifiedCut
import FivePrice901SmallWeights0
import FivePrice901SmallWeights1
import FivePrice901SmallWeights2
import FivePrice901SmallWeights3
import FivePrice901SmallWeights4
import FivePrice901SmallWeights5
import FivePrice901SmallWeights6
import FivePrice901SmallWeights7

namespace Price901SmallWeights
open FiveSeedForest FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 6200000
set_option maxRecDepth 20000

structure CheckedRow where
  row : Row
  arithmetic : Price901SmallWeights.arithmetic row
  shapes : shapeCheck row

def excluded : List CheckedRow := [
  ⟨row0,row0Arithmetic,row0Shapes⟩,
  ⟨row1,row1Arithmetic,row1Shapes⟩,
  ⟨row2,row2Arithmetic,row2Shapes⟩,
  ⟨row3,row3Arithmetic,row3Shapes⟩,
  ⟨row4,row4Arithmetic,row4Shapes⟩,
  ⟨row5,row5Arithmetic,row5Shapes⟩,
  ⟨row6,row6Arithmetic,row6Shapes⟩,
  ⟨row7,row7Arithmetic,row7Shapes⟩,
  ⟨row8,row8Arithmetic,row8Shapes⟩,
  ⟨row9,row9Arithmetic,row9Shapes⟩,
  ⟨row10,row10Arithmetic,row10Shapes⟩,
  ⟨row11,row11Arithmetic,row11Shapes⟩,
  ⟨row12,row12Arithmetic,row12Shapes⟩,
  ⟨row13,row13Arithmetic,row13Shapes⟩,
  ⟨row14,row14Arithmetic,row14Shapes⟩,
  ⟨row15,row15Arithmetic,row15Shapes⟩,
  ⟨row16,row16Arithmetic,row16Shapes⟩,
  ⟨row17,row17Arithmetic,row17Shapes⟩,
  ⟨row18,row18Arithmetic,row18Shapes⟩,
  ⟨row19,row19Arithmetic,row19Shapes⟩,
  ⟨row20,row20Arithmetic,row20Shapes⟩,
  ⟨row21,row21Arithmetic,row21Shapes⟩,
  ⟨row22,row22Arithmetic,row22Shapes⟩,
  ⟨row23,row23Arithmetic,row23Shapes⟩,
  ⟨row24,row24Arithmetic,row24Shapes⟩,
  ⟨row25,row25Arithmetic,row25Shapes⟩,
  ⟨row26,row26Arithmetic,row26Shapes⟩,
  ⟨row27,row27Arithmetic,row27Shapes⟩,
  ⟨row28,row28Arithmetic,row28Shapes⟩,
  ⟨row29,row29Arithmetic,row29Shapes⟩,
  ⟨row30,row30Arithmetic,row30Shapes⟩,
  ⟨row31,row31Arithmetic,row31Shapes⟩,
  ⟨row32,row32Arithmetic,row32Shapes⟩,
  ⟨row33,row33Arithmetic,row33Shapes⟩,
  ⟨row34,row34Arithmetic,row34Shapes⟩,
  ⟨row35,row35Arithmetic,row35Shapes⟩,
  ⟨row36,row36Arithmetic,row36Shapes⟩,
  ⟨row37,row37Arithmetic,row37Shapes⟩,
  ⟨row38,row38Arithmetic,row38Shapes⟩,
  ⟨row39,row39Arithmetic,row39Shapes⟩,
  ⟨row40,row40Arithmetic,row40Shapes⟩,
  ⟨row41,row41Arithmetic,row41Shapes⟩,
  ⟨row42,row42Arithmetic,row42Shapes⟩,
  ⟨row43,row43Arithmetic,row43Shapes⟩,
  ⟨row44,row44Arithmetic,row44Shapes⟩,
  ⟨row45,row45Arithmetic,row45Shapes⟩,
  ⟨row46,row46Arithmetic,row46Shapes⟩,
  ⟨row47,row47Arithmetic,row47Shapes⟩,
  ⟨row48,row48Arithmetic,row48Shapes⟩,
  ⟨row49,row49Arithmetic,row49Shapes⟩,
  ⟨row50,row50Arithmetic,row50Shapes⟩,
  ⟨row51,row51Arithmetic,row51Shapes⟩,
  ⟨row52,row52Arithmetic,row52Shapes⟩,
  ⟨row53,row53Arithmetic,row53Shapes⟩,
  ⟨row54,row54Arithmetic,row54Shapes⟩,
  ⟨row55,row55Arithmetic,row55Shapes⟩,
  ⟨row56,row56Arithmetic,row56Shapes⟩,
  ⟨row57,row57Arithmetic,row57Shapes⟩,
  ⟨row58,row58Arithmetic,row58Shapes⟩,
  ⟨row59,row59Arithmetic,row59Shapes⟩,
  ⟨row60,row60Arithmetic,row60Shapes⟩,
  ⟨row61,row61Arithmetic,row61Shapes⟩,
  ⟨row62,row62Arithmetic,row62Shapes⟩,
  ⟨row63,row63Arithmetic,row63Shapes⟩,
  ⟨row64,row64Arithmetic,row64Shapes⟩,
  ⟨row65,row65Arithmetic,row65Shapes⟩,
  ⟨row66,row66Arithmetic,row66Shapes⟩,
  ⟨row67,row67Arithmetic,row67Shapes⟩,
  ⟨row68,row68Arithmetic,row68Shapes⟩,
  ⟨row69,row69Arithmetic,row69Shapes⟩,
  ⟨row70,row70Arithmetic,row70Shapes⟩,
  ⟨row71,row71Arithmetic,row71Shapes⟩,
  ⟨row72,row72Arithmetic,row72Shapes⟩,
  ⟨row73,row73Arithmetic,row73Shapes⟩,
  ⟨row74,row74Arithmetic,row74Shapes⟩,
  ⟨row75,row75Arithmetic,row75Shapes⟩,
  ⟨row76,row76Arithmetic,row76Shapes⟩,
  ⟨row77,row77Arithmetic,row77Shapes⟩,
  ⟨row78,row78Arithmetic,row78Shapes⟩,
  ⟨row79,row79Arithmetic,row79Shapes⟩,
  ⟨row80,row80Arithmetic,row80Shapes⟩,
  ⟨row81,row81Arithmetic,row81Shapes⟩,
  ⟨row82,row82Arithmetic,row82Shapes⟩,
  ⟨row83,row83Arithmetic,row83Shapes⟩,
  ⟨row84,row84Arithmetic,row84Shapes⟩,
  ⟨row85,row85Arithmetic,row85Shapes⟩,
  ⟨row86,row86Arithmetic,row86Shapes⟩,
  ⟨row87,row87Arithmetic,row87Shapes⟩,
  ⟨row88,row88Arithmetic,row88Shapes⟩,
  ⟨row89,row89Arithmetic,row89Shapes⟩,
  ⟨row90,row90Arithmetic,row90Shapes⟩,
  ⟨row91,row91Arithmetic,row91Shapes⟩,
  ⟨row92,row92Arithmetic,row92Shapes⟩,
  ⟨row93,row93Arithmetic,row93Shapes⟩,
  ⟨row94,row94Arithmetic,row94Shapes⟩,
  ⟨row95,row95Arithmetic,row95Shapes⟩,
  ⟨row96,row96Arithmetic,row96Shapes⟩,
  ⟨row97,row97Arithmetic,row97Shapes⟩,
  ⟨row98,row98Arithmetic,row98Shapes⟩,
  ⟨row99,row99Arithmetic,row99Shapes⟩,
  ⟨row100,row100Arithmetic,row100Shapes⟩,
  ⟨row101,row101Arithmetic,row101Shapes⟩,
  ⟨row102,row102Arithmetic,row102Shapes⟩,
  ⟨row103,row103Arithmetic,row103Shapes⟩,
  ⟨row104,row104Arithmetic,row104Shapes⟩,
  ⟨row105,row105Arithmetic,row105Shapes⟩,
  ⟨row106,row106Arithmetic,row106Shapes⟩,
  ⟨row107,row107Arithmetic,row107Shapes⟩,
  ⟨row108,row108Arithmetic,row108Shapes⟩,
  ⟨row109,row109Arithmetic,row109Shapes⟩,
  ⟨row110,row110Arithmetic,row110Shapes⟩,
  ⟨row111,row111Arithmetic,row111Shapes⟩,
  ⟨row112,row112Arithmetic,row112Shapes⟩,
  ⟨row113,row113Arithmetic,row113Shapes⟩,
  ⟨row114,row114Arithmetic,row114Shapes⟩,
  ⟨row115,row115Arithmetic,row115Shapes⟩,
  ⟨row116,row116Arithmetic,row116Shapes⟩]

def remaining : List (List ℕ) :=
  Price901Cut.cuts.filter (fun t => !(excluded.map (fun c => c.row.cut)).contains t.reverse)

theorem remaining_count : remaining.length=54 := by decide +kernel

theorem reduce_to_weighted_cuts {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (large : 64≤d) (cheap : oddCost S (blockForest n S d)≤2)
    (price : oddPrice S (blockForest n S d)=901) (has31 : 31∈blockForest n S d) :
    ∃t∈remaining,t.toFinset=(blockForest n S d).filter (·<131072) := by
  classical
  obtain ⟨t,mem,eq⟩ := Price901Cut.classification F big h13 ids pr large cheap price has31
  have none : t.reverse∉excluded.map (fun c => c.row.cut) := by
    intro hit
    obtain ⟨c,_,matchCut⟩ := List.mem_map.mp hit
    apply excludes_row F ids pr large cheap price c.row c.arithmetic c.shapes
    rw [matchCut,List.toFinset_reverse,eq]
  have flag := Bool.eq_false_iff.mpr (fun h => none (List.contains_iff_mem.mp h))
  refine ⟨t,List.mem_filter.mpr ⟨mem,?_⟩,eq⟩
  rw [flag]
  decide

end Price901SmallWeights

#print axioms Price901SmallWeights.remaining_count
#print axioms Price901SmallWeights.reduce_to_weighted_cuts
