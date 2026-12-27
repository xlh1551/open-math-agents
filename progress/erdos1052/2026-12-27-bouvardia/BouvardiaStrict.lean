import BouvardiaDouble

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000


variable {n t f a b F q r z : ℕ} {S T : Finset ℕ}

theorem bov_strictU (D : Data n S) (seed : ArnSeed n S b) (base : 13≤a)
    (lt : a<b) (div : a∣b) : bovU n S a+2≤bovU n S b := by
  obtain ⟨G,eq⟩ := arn_div seed.odd div
  obtain ⟨low,high⟩ := bov_nearU base lt div seed.odd eq
  have part : G∣arnU b := by rw [eq];exact dvd_mul_left _ _
  have clean : ∀ s∈insert 2 S,¬s∣G := fun s m hit => arn_clean seed s m (hit.trans part)
  obtain ⟨sq,no⟩ := arn_squarefree D seed
  have paid := arn_strict D seed (by omega : 3≤a) lt div
  have cap := seed.cap
  unfold arnCost arnForest at paid
  unfold arnForest at cap
  rw [eq] at cap sq paid
  unfold bovU arnCost arnForest
  rw [eq]
  exact bov_gap D clean cap (Nat.coprime_of_squarefree_mul sq)
    (fun h => no (h.trans part)) low high paid

theorem bov_strictH (D : Data n S) (seed : BtoSeed n S b) (base : 13≤a)
    (lt : a<b) (div : a∣b) : bovH n S a+2≤bovH n S b := by
  obtain ⟨G,eq⟩ := bto_monotone D seed div
  obtain ⟨low,high⟩ := bov_nearH D seed base lt div eq
  have part : G∣btoH b := by rw [eq];exact dvd_mul_left _ _
  obtain ⟨clean,no⟩ := bto_clean D seed
  have paid := bto_strict D seed (by omega : 3≤a) lt div
  have sq := seed.sq.squarefree_of_dvd (bto_factor D seed.child)
  have cap := seed.cap
  unfold btoCost at paid
  rw [eq] at cap sq paid
  unfold bovH btoCost
  rw [eq]
  exact bov_gap D (fun s m h => clean s m (h.trans part)) cap
    (Nat.coprime_of_squarefree_mul sq) (fun h => no (h.trans part)) low high paid

#print axioms bov_strictU
#print axioms bov_strictH

end FiveSeedForest
