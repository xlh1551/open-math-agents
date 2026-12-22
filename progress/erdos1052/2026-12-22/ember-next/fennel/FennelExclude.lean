import FennelData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fennel_exclude (H : EndiveRecord e d j h u g m t f x q)
    (gs : g=49 ∨ g=57) (lo : 27≤u) : False := by
  have lg := H.large
  have ux := H.ux
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  have sp := H.main.split
  have lt := H.main.lt
  have step := endive_gap H
  have eight := H.eight
  have first : 8≤t := by omega
  have last : 2*t+25≤g := by omega
  obtain ⟨allowed,hit,rem⟩ := fennel_data H gs lo rfl
  have row := fennel_block gs first last allowed
  unfold fennelRow at row
  dsimp only at row
  rw [show g+2-2*t=u by omega,show g-t-15=m-16 by omega] at row
  obtain ⟨z,legal,eq⟩ := yucca_strip H.band.legal eight
  exact fennel_run (i:=3) H.main H.band.legal (Nat.odd_iff.mpr (by omega))
    (by omega) (by omega) (by omega) rfl hit rem ux
    (by omega : m-16≤u) (by omega) (by omega) rfl row (by omega) (by omega) rfl legal eq

#print axioms fennel_exclude

end FiveSeedForest
