import SycamorePositive

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sycamore_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p)
    (res : d ≡ A [MOD 2^w] ∨ 2^w∣d+A) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    u<2*w → w≤u → w≤3*p+g+2 := by
  intro u g lo hi
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  rcases res with md|dv
  · exact sycamore_positive H lo hi md ap size
  have hit : w<3*p+g := (sweetpea_bound H lo hi dv size).2
  omega

#print axioms sycamore_width

end FiveSeedForest
