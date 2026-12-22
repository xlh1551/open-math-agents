import SweetpeaData

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem sweetpea_bound (H : Sweetpea e d j h u g m q)
    (lo : u<2*w) (hi : w≤u) (dv : 2^w∣d+A) (size : A≤2^p) :
    u<4*p+g ∧ w<3*p+g := by
  by_cases sm : u<3
  · have := H.gap;omega
  have odd : Odd d := Nat.odd_iff.mpr (by have := H.eight;omega)
  have room : u<j := by have := H.room;omega
  have bd := sweetpea_negative H.legal (by have := H.lower.big;omega) odd H.odd H.lower.first
    H.lower.main room lo hi dv
  exact sweetpea_length H.lower.main room hi dv (sweetpea_margin H (by omega)).2 size bd H.scale

theorem sweetpea_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (dv : 2^w∣d+A) (size : A≤2^p) :
    let u := e-2*bayWidth d
    let g := e+4-4*bayHeight d
    u<2*w → w≤u → u<4*p+g ∧ w<3*p+g := by
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  exact fun lo hi => sweetpea_bound H lo hi dv size

#print axioms sweetpea_bound
#print axioms sweetpea_width

end FiveSeedForest
