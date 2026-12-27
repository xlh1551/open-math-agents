import CannaDeficit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {n b E d i F j k t : ℕ} {S : Finset ℕ}

theorem cnn_step (D : Data n S) (seed : ArnSeed n S (b*E))
    (hi : cltCut d ≤ b) (div : i ∣ E) (sub : cngBlock b E i * F ∣ arnU (b*E)) :
    let W := forest (ordinary n S) F
    let T := forest (ordinary n S) (cngBlock b E i * F)
    oddCost S W + 1 ≤ oddCost S T ∧
      oddCost S W + d*clnScore d S W + d ≤ oddCost S T + d*clnScore d S T := by
  intro W T
  let G := cngBlock b E i
  let V := forest (ordinary n S) G
  let k := b*i.totient
  have part : G ∣ arnU (b*E) := (dvd_mul_right G F).trans sub
  have clean : ∀ s ∈ insert 2 S, ¬s ∣ G :=
    fun s m hit => arn_clean seed s m (hit.trans part)
  have cap := arn_cap seed.cap sub
  have one := arn_cap seed.cap part
  obtain ⟨sq, avoid⟩ := arn_squarefree D seed
  have no : ¬3 ∣ G := fun hit => avoid (hit.trans part)
  have cop := Nat.coprime_of_squarefree_mul (sq.squarefree_of_dvd sub)
  have split : oddCost S T = oddCost S V + oddCost S W := arn_sum D cap cop
  have inc : W ∪ V ⊆ T :=
    union_subset (arn_mono _ (dvd_mul_left F G)) (arn_mono _ (dvd_mul_right G F))
  obtain ⟨t, cut, odd, window⟩ := cnn_window D seed hi div
  have pos : 0 < G := cng_block_pos b E i
  have paid : 0 < oddCost S V := cnn_paid (k:=k) D pos clean one no
    (by unfold cltCut at cut; omega) odd window
  constructor
  · omega
  by_cases large : d ≤ oddCost S V
  · have mono := cln_mono d S (show W ⊆ T from subset_union_left.trans inc)
    rw [add_right_comm]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ mono)
  have low : 1-1/(2:ℚ)^t < cngNorm b E i := by
    rcases window with h|h
    · exact (sub_le_self _ (by positivity)).trans_lt h.1
    exact h.1
  have high : cngNorm b E i ≤ 1+2/(2:ℚ)^t := by
    rcases window with h|h
    · exact h.2
    exact h.2.le.trans ((sub_le_self _ (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have gap := cnn_deficit (k:=k) D pos clean one cut low high paid (lt_of_not_ge large)
  have rise := cln_rise D no inc (arn_disjoint D cap cop).symm (lt_of_not_ge large) gap
  rw [add_assoc, ←Nat.mul_succ]
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ rise)

#print axioms cnn_step

end FiveSeedForest
