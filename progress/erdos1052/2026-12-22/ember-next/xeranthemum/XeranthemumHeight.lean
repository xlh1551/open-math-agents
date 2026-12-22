import XeranthemumResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem xer_height (data : Data n S) (free : CamelliaFree n S d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (pos : 0<p) :
    let e := padicValNat 2 n
    let L := bayWidth d-bayHeight d
    let s := Nat.log 2 e
    let g := e+4-4*bayHeight d
    let r := (xerMismatch x L p).card
    288*2^r*(xerSpan e d p)^2≤e^2 ∨
      (p≤s ∧ (r<10 ∨ r+Nat.log 2 g+7<s)) →
    4*bayHeight d+s≤e+15 := by
  intro e L s g r cond
  by_contra! fail
  have bad : PoppyBad e d := ⟨n,S,data,free,rfl,fail⟩
  obtain ⟨bound,lg⟩ := xer_mismatch_count bad which pos
  rcases cond with small|⟨cap,no⟩
  · exact bound.not_ge small
  exact no.elim (lg cap).2.not_gt (lg cap).1.not_gt

theorem xer_nine_boundaries (data : Data n S) (free : CamelliaFree n S d)
    (which : x=2^bayWidth d-d ∨ x=d-1 ∨ x=d) (cuts : Finset ℕ)
    (few : cuts.card≤9)
    (pieces : XerPieces x (bayWidth d-bayHeight d) (Nat.log 2 (padicValNat 2 n)) cuts) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  have bad : PoppyBad (padicValNat 2 n) d := ⟨n,S,data,free,rfl,fail⟩
  have := ((xer_piece_count bad which pieces).2 (le_refl _)).2
  omega

#print axioms xer_height
#print axioms xer_nine_boundaries

end FiveSeedForest
