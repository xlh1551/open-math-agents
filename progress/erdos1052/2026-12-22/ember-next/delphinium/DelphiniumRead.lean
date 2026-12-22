import DelphiniumPrefix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem delphinium_read (H : Waterlily d j h m q) (val : q=2^(m-2)+z)
    (zp : 0<z) (small : z^2≤2^(m-2)) :
    ∃ Y, Ivy Y ∧ 2^(m-2)∣Y+z := by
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
  have dv : W∣x/2+z := by
    have ex : x/2+z+2*W=2*2^h*W := by
      rw [show 2^h*(4*W)=2*(2*2^h*W) by ring] at eq
      omega
    exact (Nat.dvd_add_left (dvd_mul_left W 2)).mp (by rw [ex];exact dvd_mul_left _ _)
  exact ⟨x/2,iy,dv⟩

#print axioms delphinium_read

end FiveSeedForest
