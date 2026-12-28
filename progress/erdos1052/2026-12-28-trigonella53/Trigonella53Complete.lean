import Trigonella53Primes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 20000

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

variable {n : ℕ} {S : Finset ℕ}

/-- Count the outside ordinary primes, repeated bases and binary
side separately. The three contributions are disjoint. -/
theorem tgn_complete (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13) (at60 : kdnM n S = 60) :
    33 ≤ (kdnOutside n S false).card ∧ 60 ≤ n.primeFactors.card := by
  have prior := tgn_outside D large cost at60
  have parity := tgn_parity D large cost at60
  have outside : 33 ≤ (kdnOutside n S false).card := by omega
  have binary := tgn_binary D large cost at60
  have five : S.card = 5 := by rw [(scl_equality D large cost).1]; decide
  have inc : kdnOutside n S false ⊆ crdOutside n S \ S := sdiff_subset
  have enough := outside.trans (card_le_card inc)
  have left : (crdOutside n S \ S).card + S.card = (crdOutside n S).card :=
    card_sdiff_add_card_eq_card (crd_cover D)
  have sub : sourceForest n S 2 ⊆ ordinary n S := filter_subset _ _
  have part : insert 2 (sourceForest n S 2) ⊆ n.primeFactors :=
    insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      two_dvd_of_isUnitaryPerfect D.perfect, D.perfect.2.ne'⟩)
      (fun _ m => (mem_filter.mp (sub m)).1)
  have total : (crdOutside n S).card + (insert 2 (sourceForest n S 2)).card =
      n.primeFactors.card := card_sdiff_add_card_eq_card part
  exact ⟨outside, by omega⟩

theorem tgn_raise (D : Data n S) (large : 17 ≤ padicValNat 2 n)
    (cost : oddCost S (sourceForest n S 2) = 13)
    (small : (kdnOutside n S false).card < 33 ∨ n.primeFactors.card < 60) :
    61 ≤ kdnM n S := by
  have lower := thl_complete D large cost
  by_contra! upper
  obtain ⟨outside, total⟩ := tgn_complete D large cost (by omega)
  omega

#print axioms tgn_complete
#print axioms tgn_raise

end FiveSeedForest
