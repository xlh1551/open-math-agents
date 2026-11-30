import FiveNoFiveIndexShapes
import FivePrice1501ExtensionSound
import FivePrice1501ClassifiedCut
import FivePrice1501ExtensionCase0
import FivePrice1501ExtensionCase1
import FivePrice1501ExtensionCase2
import FivePrice1501ExtensionCase3
import FivePrice1501ExtensionCase4
import FivePrice1501ExtensionCase5
import FivePrice1501ExtensionCase6

namespace FiveSeedForest
open FiveNoFive FiveSuccessorCatalog FermatSquarefree Finset Price1501Extension
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000

/-- None of the seven classified price-1501 cuts extends to an actual
prime-index component. -/
theorem price1501_impossible {n d : ℕ} {S : Finset ℕ} (F : Data n S)
    (big : 25≤padicValNat 2 n) (h13 : 13∣n) (ids : d∣padicValNat 2 n)
    (pr : d.Prime) (other : d≠7) (cheap : oddCost S (blockForest n S d)≤2)
    (has31 : 31∈blockForest n S d) :
    oddPrice S (blockForest n S d)≠1501 := by
  classical
  intro price
  have bound : 1777≤d := by
    by_contra! h
    rcases middle_prime_index F pr ids (by omega) with seven | high <;> omega
  have large : 64≤d := by omega
  obtain ⟨t,mem,eq⟩ := Price1501Cut.classification F big h13 ids pr large cheap price has31
  have reversible : t.reverse.toFinset=(blockForest n S d).filter (·<131072) := by
    simpa using eq
  have choice := (show ∀w∈Price1501Cut.cuts, w.reverse∈
    [Case0.base,Case1.base,Case2.base,Case3.base,Case4.base,Case5.base,Case6.base] by decide +kernel) t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
  rcases choice with h|h|h|h|h|h|h
  · exact excludes F ids pr large cheap price Case0.base Case0.extras Case0.pool Case0.labels Case0.comp
      Case0.coverage Case0.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case0.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case0.checked (by rw [←h,reversible])
  · exact excludes F ids pr large cheap price Case1.base Case1.extras Case1.pool Case1.labels Case1.comp
      Case1.coverage Case1.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case1.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case1.checked (by rw [←h,reversible])
  · exact excludes F ids pr large cheap price Case2.base Case2.extras Case2.pool Case2.labels Case2.comp
      Case2.coverage Case2.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case2.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case2.checked (by rw [←h,reversible])
  · exact excludes F ids pr large cheap price Case3.base Case3.extras Case3.pool Case3.labels Case3.comp
      Case3.coverage Case3.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case3.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case3.checked (by rw [←h,reversible])
  · exact excludes F ids pr large cheap price Case4.base Case4.extras Case4.pool Case4.labels Case4.comp
      Case4.coverage Case4.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case4.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case4.checked (by rw [←h,reversible])
  · exact excludes F ids pr large cheap price Case5.base Case5.extras Case5.pool Case5.labels Case5.comp
      Case5.coverage Case5.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case5.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case5.checked (by rw [←h,reversible])
  · exact excludes F ids pr large cheap price Case6.base Case6.extras Case6.pool Case6.labels Case6.comp
      Case6.coverage Case6.witnesses (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ∀q∈Case6.pool, q≠2 ∧ q∉({11,17,19,41,53,79}:Finset ℕ); decide +kernel)
      Case6.checked (by rw [←h,reversible])

end FiveSeedForest

#print axioms FiveSeedForest.price1501_impossible
