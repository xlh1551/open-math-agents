import VeronicaEdge

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem veronica_grade (bad : PoppyBad e d)
    (H : GingerRecord e d (bayWidth d) (bayHeight d) u g m q k)
    (neg : e%8=3 ∨ e%8=5) : g=3 ∨ 9≤g := by
  have grade := H.grade
  have od := H.odd
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,_,gp,_,res,_⟩ := (gardenia_data D free).resolve_left fail.not_ge
  omega

#print axioms veronica_grade

end FiveSeedForest
