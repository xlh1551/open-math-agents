import XanthorhizaComplete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ybl_low (bad : PoppyBad e d) (dist : u=elmDistance e (2*bayWidth d))
    (low : 2*bayWidth d≤e) :
    ∃ q l, PeonyLower e d (bayWidth d) (bayHeight d) u q ∧ Ivy (d-1) ∧ d%8=1 ∧
      u%2=1 ∧ 82≤bayWidth d ∧ 2^42<q ∧ q<2^l ∧ 2*l+4*bayHeight d=e+u+4 := by
  obtain ⟨v,l,q,H⟩ := ist_record bad low
  have eq : u=v := by have := H.lower.split;unfold elmDistance at dist;omega
  subst v
  have gap := ist_gap bad H
  have lt := (lantana_bound H.band).1
  have deep := (Nat.pow_le_pow_right (by decide : 0<2) (show 42≤l-2 by omega)).trans_lt lt
  exact ⟨q,l,H.lower,H.band.legal,H.eight,H.odd,H.room,deep,H.upper,H.scale⟩

theorem ybl_bits (legal : Ivy (d-1)) (res : d%8=1) (ot : t%2=1) (cap : t≤6) :
    ¬d*(1+2^t) ≡ 1 [MOD 2048] := by
  intro hit
  obtain ⟨z,hz,eq⟩ := yucca_strip legal res
  unfold Nat.ModEq at hit
  rcases (show t=1 ∨ t=3 ∨ t=5 by omega) with rfl|rfl|rfl
  · norm_num at hit
    omega
  · norm_num at hit
    have cut : z%16=7 := by omega
    cases hz <;> omega
  norm_num at hit
  have cut : z%256=124 := by omega
  have first := yucca_even hz (by omega)
  have second := yucca_even first (by omega)
  have tail : ∀ w : ℕ, Ivy w → w%64≠31 := by
    intro w hw
    cases hw with
    | zero => decide
    | even => omega
    | ones next => cases next <;> omega
  exact tail _ second (by omega)

#print axioms ybl_low
#print axioms ybl_bits

end FiveSeedForest
