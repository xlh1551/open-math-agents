import FivePrice361Extend25
import FivePrice361Extend31
import FivePrice361Extend35

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

/-- A cheap prime-index component other than the exceptional index 7
that contains 31 cannot have odd successor price 19² in either five-source branch. -/
theorem price361_impossible {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (cheap : oddCost S (blockForest n S d)≤2)
    (has31 : 31∈blockForest n S d) :
    oddPrice S (blockForest n S d)≠361 := by
  classical
  intro price
  have bound : 1777≤d := by
    by_contra! hi
    exact other (no_index_below_1777 F ids pr dvd_rfl hi)
  obtain ⟨cut,mem,cutEq⟩ := Price361Extend25.two_cut_classification F big h13 ids pr other
    (by omega) cheap price has31
  have cases : Price361Extend25.remainingCuts =
      [[31,61,127,8191,31231],[31,61,127,8191,31231,131071]] := by decide +kernel
  rw [cases] at mem
  simp at mem
  rcases mem with rfl|rfl
  · exact Price361Extend31.excludes_without_131071 F ids pr (by omega) cheap price cutEq.symm
  · exact Price361Extend35.excludes_with_131071 F ids pr (by omega) cheap price cutEq.symm

end FiveSeedForest

#print axioms FiveSeedForest.price361_impossible
