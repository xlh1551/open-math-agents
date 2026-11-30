import FivePrice901Dispatch17
import FivePrice901Route29
import FivePrice901Route39
import FivePrice901Route45

namespace FiveSeedForest

open Price901Route FiveNoFive FermatSquarefree Finset
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

private theorem dispatch17 : Stage29.inputRoster = Stage29.inputs := by decide +kernel

private theorem dispatch29 : Stage29.outputs = Stage39.inputs := by decide +kernel

private theorem dispatch39 : Stage39.outputs = Stage45.priorCuts := by decide +kernel

/-- Under the standing hypotheses for the two-cost forest, its odd price cannot be 901. -/
theorem price901_impossible {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25 ≤ padicValNat 2 n) (h13 : 13 ∣ n) (ids : d ∣ padicValNat 2 n)
    (pr : d.Prime) (large : 64 ≤ d) (cheap : oddCost S (blockForest n S d) ≤ 2)
    (price : oddPrice S (blockForest n S d) = 901) (has31 : 31 ∈ blockForest n S d) :
    False := by
  obtain ⟨small, mem17, cut17⟩ :=
    Price901SmallWeights.reduce_to_weighted_cuts F big h13 ids pr large cheap price has31
  have start : (blockForest n S d).filter (· < 2^17) = small.reverse.toFinset := by
    rw [List.toFinset_reverse]
    exact cut17.symm
  obtain ⟨medium, mem29, cut29⟩ :=
    Stage29.refine F ids pr large cheap price small.reverse (dispatch17 ▸ Stage29.small_cuts_dispatch small mem17) start
  obtain ⟨largeCut, mem39, cut39⟩ :=
    Stage39.refine F ids pr large cheap price medium (dispatch29 ▸ mem29) cut29
  exact Stage45.excludes_prior_cuts F ids pr large cheap price largeCut (dispatch39 ▸ mem39) cut39

end FiveSeedForest

#print axioms FiveSeedForest.price901_impossible
