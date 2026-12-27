import CannaSum

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n b E d : ℕ} {S : Finset ℕ}

theorem cnn_count (D : Data n S) (seed : ArnSeed n S (b*E))
    (hi : cltCut d ≤ b) :
    E.divisors.card - 1 ≤ arnCost n S (b*E) ∧
    d*(E.divisors.card - 1) ≤ arnCost n S (b*E) + d*(clnMarks d S).card := by
  let J := E.divisors.erase 1
  let T := forest (ordinary n S) (∏ i ∈ J, cngBlock b E i)
  have ne : E ≠ 0 := (Nat.pos_of_mul_pos_left seed.odd.pos).ne'
  have count : J.card = E.divisors.card - 1 :=
    card_erase_of_mem (Nat.one_mem_divisors.mpr ne)
  obtain ⟨first,second⟩ := cnn_sum D seed hi J Subset.rfl
  have cost : oddCost S T ≤ arnCost n S (b*E) :=
    arn_cost_mono S (arn_mono _ (cnn_subset D seed (H:=J) Subset.rfl))
  have marks : clnScore d S T ≤ (clnMarks d S).card :=
    card_le_card inter_subset_right
  rw [←count]
  exact ⟨first.trans cost, second.trans (Nat.add_le_add cost (Nat.mul_le_mul_left d marks))⟩

theorem cnn_complete (D : Data n S) (split : padicValNat 2 n = b*E)
    (hi : cltCut d ≤ b) :
    let K := oddCost S (sourceForest n S 2)
    E.divisors.card ≤ K+1 ∧ d*(E.divisors.card-1) ≤ K+16*d^7 := by
  intro K
  have seed := arn_start D
  have cap := arn_initial_bound D
  rw [split] at seed cap
  obtain ⟨one,many⟩ := cnn_count D seed hi
  have extra : d*(clnMarks d S).card ≤ 16*d^7 := by
    by_cases pos : d=0
    · simp [pos]
    have h : cltCut d+1 ≤ 16*d := by unfold cltCut;omega
    calc
      _ ≤ d*((16*d)*d^5) := Nat.mul_le_mul_left d
        ((cln_card D.shape).trans (Nat.mul_le_mul_right _ h))
      _ = _ := by ring
  have le : E.divisors.card-1 ≤ K := one.trans cap
  exact ⟨by omega,many.trans (Nat.add_le_add cap extra)⟩

#print axioms cnn_count
#print axioms cnn_complete

end FiveSeedForest
