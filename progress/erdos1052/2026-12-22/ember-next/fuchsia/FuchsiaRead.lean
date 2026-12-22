import EuphorbiaSquare

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fuchsia_read (H : Waterlily d j h m q) (val : q=2^(m-2)+z)
    (zp : 0<z) (small : z^2≤2^(m-2)) :
    ∃ Y, Ivy Y ∧ Y+z+2*2^(m-2)=2*2^h*2^(m-2) := by
  let W := 2^(m-2)
  have mp := H.high
  have wp : 0<W := by unfold W;positivity
  obtain ⟨N,id,lo,hi⟩ := delphinium_first wp val zp small
  have rp : 2^m=4*W := by
    unfold W
    rw [show (4:ℕ)=2^2 by decide,←pow_add,Nat.add_sub_of_le mp]
  rw [←rp] at lo hi
  have eq := H.read m N (by omega) lo hi
  rw [rp] at eq
  generalize hit : (d-1)/2^(j-h-m)=x at eq
  have ev : x=2*(x/2) := by
    rw [show 2^h*(4*W)=4*(2^h*W) by ring] at eq
    omega
  have iy := lantana_cut H.legal (hit.trans ev)
  refine ⟨x/2,iy,?_⟩
  change x/2+z+2*W=2*2^h*W
  rw [show 2^h*(4*W)=2*(2*2^h*W) by ring] at eq
  omega

#print axioms fuchsia_read

end FiveSeedForest
